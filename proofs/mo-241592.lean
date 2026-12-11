import OMAStatements.S_mo_241592

open OMA.S_mo_241592

namespace OMA.P_mo_241592

-- Section 1: finSum and matrix algebra lemmas

lemma finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h ⟨m, Nat.lt_succ_self m⟩]

lemma finSum_zero (n : Nat) : finSum (n := n) (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih]
    omega

lemma finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

lemma finSum_sub {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

lemma finSum_neg {n : Nat} (f : Fin n → Int) :
    finSum (fun i => -f i) = -finSum f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc)]
    omega

lemma finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

lemma finSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp [finSum]
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), Int.add_mul]

lemma finSum_ite_eq {n : Nat} (r : Fin n) (f : Fin n → Int) :
    finSum (fun i => if i = r then f i else 0) = f r := by
  induction n with
  | zero => exact Fin.elim0 r
  | succ m ih =>
    simp only [finSum]
    by_cases hr : r.val = m
    · have hr_eq : r = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hr
      subst hr_eq
      have h0 : finSum (fun i : Fin m => if i.castSucc = ⟨m, Nat.lt_succ_self m⟩ then f i.castSucc else 0) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero m
        · intro i
          have hne : i.castSucc ≠ ⟨m, Nat.lt_succ_self m⟩ := by
            intro h
            have := congrArg Fin.val h
            simp at this
            omega
          simp [hne]
      rw [h0]
      simp
    · have hrm : r.val < m := by omega
      let r' : Fin m := ⟨r.val, hrm⟩
      have hr_eq : r = r'.castSucc := Fin.ext rfl
      rw [hr_eq]
      have hne_last : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ r'.castSucc := by
        intro h
        have := congrArg Fin.val h
        simp [r'] at this
        omega
      have hcast : ∀ i : Fin m, (i.castSucc = r'.castSucc) ↔ (i = r') := by
        intro i
        constructor
        · intro h
          exact Fin.ext (by have := congrArg Fin.val h; simpa using this)
        · intro h
          rw [h]
      have hsub : finSum (fun i : Fin m => if i.castSucc = r'.castSucc then f i.castSucc else 0) =
          finSum (fun i : Fin m => if i = r' then f i.castSucc else 0) :=
        finSum_congr (fun i => by simp [hcast i])
      rw [hsub, ih r' (fun i => f i.castSucc)]
      simp [hne_last]

lemma finSum_single {n : Nat} (r : Fin n) (c : Int) (f : Fin n → Int) :
    finSum (fun i => (if i = r then c else 0) * f i) = c * f r := by
  rw [finSum_congr (g := fun i => if i = r then c * f i else 0)]
  · exact finSum_ite_eq r (fun i => c * f i)
  · intro i
    split_ifs <;> simp

lemma finSum_single_right {n : Nat} (f : Fin n → Int) (r : Fin n) (c : Int) :
    finSum (fun i => f i * (if i = r then c else 0)) = f r * c := by
  rw [finSum_congr (g := fun i => if i = r then f i * c else 0)]
  · exact finSum_ite_eq r (fun i => f i * c)
  · intro i
    split_ifs <;> simp

lemma finSum_ite_prop_eq {n : Nat} {P : Fin n → Prop} [DecidablePred P] (r : Fin n)
    (hP : ∀ i, P i ↔ i = r) (f : Fin n → Int) :
    finSum (fun i => if P i then f i else 0) = f r := by
  rw [finSum_congr (g := fun i => if i = r then f i else 0)]
  · exact finSum_ite_eq r f
  · intro i
    simp [hP i]

lemma finSum_ite_prop_false {n : Nat} {P : Fin n → Prop} [DecidablePred P]
    (hP : ∀ i, ¬P i) (f : Fin n → Int) :
    finSum (fun i => if P i then f i else 0) = 0 := by
  rw [finSum_congr (g := fun _ => 0)]
  · exact finSum_zero n
  · intro i
    simp [hP i]

lemma finSum_swap_nm : ∀ {m n : Nat} (f : Fin m → Fin n → Int),
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j)) := by
  intro m
  induction m with
  | zero =>
    intro n f
    simp only [finSum]
    symm
    exact (finSum_congr (fun _ => rfl)).trans (finSum_zero n)
  | succ k ih =>
    intro n f
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSum_add]

lemma matMul_assoc {n : Nat} (A B C : Fin n → Fin n → Int) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  calc
    finSum (fun k => finSum (fun m => A i m * B m k) * C k j)
      = finSum (fun k => finSum (fun m => A i m * B m k * C k j)) := by
        apply finSum_congr
        intro k
        rw [← finSum_mul_right]
    _ = finSum (fun m => finSum (fun k => A i m * B m k * C k j)) := finSum_swap_nm _
    _ = finSum (fun m => finSum (fun k => A i m * (B m k * C k j))) := by
        apply finSum_congr
        intro m
        apply finSum_congr
        intro k
        exact Int.mul_assoc _ _ _
    _ = finSum (fun m => A i m * finSum (fun k => B m k * C k j)) := by
        apply finSum_congr
        intro m
        exact finSum_mul_left _ _

lemma matMul_id_left {n : Nat} (A : Fin n → Fin n → Int) :
    matMul (idMat n) A = A := by
  funext i j
  simp only [matMul, idMat]
  rw [finSum_congr (g := fun k => (if k = i then (1 : Int) else 0) * A k j)]
  · rw [finSum_single i 1 (fun k => A k j)]
    omega
  · intro k
    by_cases h : i = k
    · subst h; simp
    · have h' : k ≠ i := Ne.symm h; simp [h, h']

lemma matMul_id_right {n : Nat} (A : Fin n → Fin n → Int) :
    matMul A (idMat n) = A := by
  funext i j
  simp only [matMul, idMat]
  rw [finSum_single_right (fun k => A i k) j 1]
  omega

lemma matTranspose_mul {n : Nat} (A B : Fin n → Fin n → Int) :
    matTranspose (matMul A B) = matMul (matTranspose B) (matTranspose A) := by
  funext i j
  simp only [matTranspose, matMul]
  apply finSum_congr
  intro k
  exact Int.mul_comm _ _

lemma matTranspose_id {n : Nat} : matTranspose (idMat n) = idMat n := by
  funext i j
  simp only [matTranspose, idMat]
  by_cases h : j = i
  · subst h; simp
  · have h' : i ≠ j := Ne.symm h; simp [h, h']

lemma finSum_dvd {n : Nat} (d : Int) (f : Fin n → Int) (h : ∀ i, d ∣ f i) :
    d ∣ finSum f := by
  induction n with
  | zero => exact ⟨0, (Int.mul_zero d).symm⟩
  | succ m ih =>
    simp only [finSum]
    exact Int.dvd_add (ih (fun i => f i.castSucc) (fun i => h i.castSucc)) (h ⟨m, Nat.lt_succ_self m⟩)

-- Section 2: General mutation properties (Part 1)

lemma mutateB_skew {n : Nat} (B : Fin n → Fin n → Int) (hskew : IsSkewSymm B) (k : Fin n) :
    IsSkewSymm (mutateB B k) := by
  intro i j
  dsimp only [mutateB]
  by_cases hik : i = k ∨ j = k
  · have hjk : j = k ∨ i = k := hik.symm
    rw [if_pos hjk, if_pos hik, hskew i j]
  · have hjk : ¬(j = k ∨ i = k) := fun h => hik h.symm
    rw [if_neg hjk, if_neg hik, hskew i j, hskew k j, hskew i k]
    have h1 : -(-B k j) = B k j := Int.neg_neg _
    have h2 : -(-B i k) = B i k := Int.neg_neg _
    rw [h1, h2, Int.mul_comm (posPart (B k j)) (posPart (B i k)),
        Int.mul_comm (posPart (-B k j)) (posPart (-B i k))]
    omega

lemma mutateB_invol {n : Nat} (B : Fin n → Fin n → Int) (k : Fin n) :
    mutateB (mutateB B k) k = B := by
  funext i j
  dsimp only [mutateB]
  by_cases hik : i = k ∨ j = k
  · rw [if_pos hik, if_pos hik]
    omega
  · have hkk1 : (i = k ∨ k = k) := Or.inr rfl
    have hkk2 : (k = k ∨ j = k) := Or.inl rfl
    rw [if_neg hik, if_neg hik, if_pos hkk1, if_pos hkk2]
    have h1 : -(-B i k) = B i k := by omega
    have h2 : -(-B k j) = B k j := by omega
    rw [h1, h2]
    omega

lemma mutateC_invol {n : Nat} (B C : Fin n → Fin n → Int) (k : Fin n) :
    mutateC (mutateB B k) (mutateC B C k) k = C := by
  funext i j
  dsimp only [mutateC, mutateB]
  by_cases hjk : j = k
  · rw [if_pos hjk, if_pos hjk]
    omega
  · have hkk : (k = k ∨ j = k) := Or.inl rfl
    rw [if_neg hjk, if_neg hjk, if_pos (rfl : k = k), if_pos hkk]
    have h1 : -(-C i k) = C i k := by omega
    have h2 : -(-B k j) = B k j := by omega
    rw [h1, h2]
    omega

def elemE {n : Nat} (B : Fin n → Fin n → Int) (k : Fin n) (sgn : Int) :
    Fin n → Fin n → Int :=
  fun r j =>
    if j = k then (if r = k then -1 else 0)
    else (if r = j then 1 else 0) + (if r = k then posPart (sgn * B k j) else 0)

lemma elemE_sq {n : Nat} (B : Fin n → Fin n → Int) (k : Fin n) (sgn : Int) :
    matMul (elemE B k sgn) (elemE B k sgn) = idMat n := by
  funext r j
  simp only [matMul, idMat]
  by_cases hjk : j = k
  · subst hjk
    have hcol : ∀ m : Fin n, elemE B j sgn m j = if m = j then -1 else 0 := by
      intro m; simp [elemE]
    rw [finSum_congr (fun m => by rw [hcol m])]
    rw [finSum_single_right (fun m => elemE B j sgn r m) j (-1)]
    simp only [elemE, if_pos rfl]
    by_cases hrj : r = j <;> simp [hrj]
  · have hcol : ∀ m : Fin n, elemE B k sgn m j =
        (if m = j then 1 else 0) + (if m = k then posPart (sgn * B k j) else 0) := by
      intro m; simp [elemE, hjk]
    rw [finSum_congr (fun m => by rw [hcol m, Int.mul_add])]
    rw [finSum_add]
    rw [finSum_single_right (fun m => elemE B k sgn r m) j 1]
    rw [finSum_single_right (fun m => elemE B k sgn r m) k (posPart (sgn * B k j))]
    simp only [elemE, hjk, if_pos rfl, if_neg hjk]
    by_cases hrk : r = k
    · subst hrk
      have hkj : r ≠ j := Ne.symm hjk
      simp [hkj]
      omega
    · by_cases hrj : r = j
      · subst hrj; simp [hrk]
      · simp [hrk, hrj]

lemma mutateC_eq_mul_elemE {n : Nat} (B C : Fin n → Fin n → Int) (k : Fin n) (sgn : Int)
    (hsgn : sgn = 1 ∨ sgn = -1) (hcol : ∀ i : Fin n, 0 ≤ sgn * C i k) :
    mutateC B C k = matMul C (elemE B k sgn) := by
  funext i j
  simp only [mutateC, matMul]
  by_cases hjk : j = k
  · subst hjk
    have hcolE : ∀ m : Fin n, elemE B j sgn m j = if m = j then -1 else 0 := by
      intro m; simp [elemE]
    rw [finSum_congr (fun m => by rw [hcolE m])]
    rw [finSum_single_right (fun m => C i m) j (-1)]
    simp
  · have hcolE : ∀ m : Fin n, elemE B k sgn m j =
        (if m = j then 1 else 0) + (if m = k then posPart (sgn * B k j) else 0) := by
      intro m; simp [elemE, hjk]
    rw [finSum_congr (fun m => by rw [hcolE m, Int.mul_add])]
    rw [finSum_add]
    rw [finSum_single_right (fun m => C i m) j 1]
    rw [finSum_single_right (fun m => C i m) k (posPart (sgn * B k j))]
    rw [if_neg hjk]
    have hci := hcol i
    rcases hsgn with rfl | rfl
    · have hci' : 0 ≤ C i k := by omega
      have hp1 : posPart (C i k) = C i k := by simp only [posPart]; split_ifs <;> omega
      have hp2 : posPart (-C i k) = 0 := by simp only [posPart]; split_ifs <;> omega
      rw [hp1, hp2, Int.zero_mul, Int.sub_zero, Int.one_mul]
      omega
    · have hci' : C i k ≤ 0 := by omega
      have hp1 : posPart (C i k) = 0 := by simp only [posPart]; split_ifs <;> omega
      have hp2 : posPart (-C i k) = -C i k := by simp only [posPart]; split_ifs <;> omega
      rw [hp1, hp2, Int.zero_mul, Int.add_zero]
      have hneg : -1 * B k j = -B k j := by omega
      rw [hneg]
      by_cases hb : 0 ≤ -B k j
      · simp only [posPart, if_pos hb]
        rw [Int.neg_mul, Int.sub_eq_add_neg, Int.neg_neg]
        omega
      · simp only [posPart, if_neg hb]
        omega

lemma posPart_skew_identity (sgn a b : Int) (hsgn : sgn = 1 ∨ sgn = -1) :
    posPart (sgn * a) * b - a * posPart (sgn * b) =
    posPart (-a) * posPart b - posPart a * posPart (-b) := by
  by_cases ha0 : a = 0
  · subst ha0; simp [posPart]
  · by_cases hb0 : b = 0
    · subst hb0; simp [posPart]
    · rcases hsgn with rfl | rfl <;> simp only [posPart]
      · have h1 : 1 * a = a := by omega
        have h2 : 1 * b = b := by omega
        rw [h1, h2]
        by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
        · rw [if_pos ha, if_pos hb, if_neg (by omega : ¬(0 ≤ -a)), if_neg (by omega : ¬(0 ≤ -b))]
          omega
        · rw [if_pos ha, if_neg hb, if_neg (by omega : ¬(0 ≤ -a)), if_pos (by omega : 0 ≤ -b)]
          grind
        · rw [if_neg ha, if_pos hb, if_pos (by omega : 0 ≤ -a), if_neg (by omega : ¬(0 ≤ -b))]
          grind
        · rw [if_neg ha, if_neg hb, if_pos (by omega : 0 ≤ -a), if_pos (by omega : 0 ≤ -b)]
          omega
      · have h1 : -1 * a = -a := by omega
        have h2 : -1 * b = -b := by omega
        rw [h1, h2]
        by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
        · rw [if_neg (by omega : ¬(0 ≤ -a)), if_neg (by omega : ¬(0 ≤ -b)), if_pos ha, if_pos hb]
        · rw [if_neg (by omega : ¬(0 ≤ -a)), if_pos (by omega : 0 ≤ -b), if_pos ha, if_neg hb]
          grind
        · rw [if_pos (by omega : 0 ≤ -a), if_neg (by omega : ¬(0 ≤ -b)), if_neg ha, if_pos hb]
          grind
        · rw [if_pos (by omega : 0 ≤ -a), if_pos (by omega : 0 ≤ -b), if_neg ha, if_neg hb]
          grind

lemma mutateB_eq_congr_elemE {n : Nat} (B : Fin n → Fin n → Int) (hskew : IsSkewSymm B)
    (k : Fin n) (sgn : Int) (hsgn : sgn = 1 ∨ sgn = -1) :
    matMul (matMul (matTranspose (elemE B k sgn)) B) (elemE B k sgn) = mutateB B k := by
  have hBkk : B k k = 0 := by
    have := hskew k k
    omega
  have hBE : ∀ r j : Fin n, matMul B (elemE B k sgn) r j =
      if j = k then -B r k else B r j + B r k * posPart (sgn * B k j) := by
    intro r j
    simp only [matMul]
    by_cases hjk : j = k
    · subst hjk
      have hsum : finSum (fun m => B r m * elemE B j sgn m j) =
          finSum (fun m => B r m * if m = j then -1 else 0) :=
        finSum_congr (fun m => by simp [elemE])
      rw [hsum, finSum_single_right (fun m => B r m) j (-1)]
      simp
    · have hsum : finSum (fun m => B r m * elemE B k sgn m j) =
          finSum (fun m => B r m * (if m = j then 1 else 0) +
            B r m * (if m = k then posPart (sgn * B k j) else 0)) :=
        finSum_congr (fun m => by simp [elemE, hjk, Int.mul_add])
      rw [hsum, finSum_add]
      rw [finSum_single_right (fun m => B r m) j 1]
      rw [finSum_single_right (fun m => B r m) k (posPart (sgn * B k j))]
      simp [hjk]
  funext i j
  rw [matMul_assoc]
  have hmat : matMul (matTranspose (elemE B k sgn)) (matMul B (elemE B k sgn)) i j =
      finSum (fun r => elemE B k sgn r i *
        (if j = k then -B r k else B r j + B r k * posPart (sgn * B k j))) := by
    simp only [matMul, matTranspose]
    exact finSum_congr (fun r => by
      change elemE B k sgn r i * matMul B (elemE B k sgn) r j = _
      rw [hBE r j])
  rw [hmat]
  dsimp only [mutateB]
  by_cases hik : i = k
  · subst hik
    have hsum : finSum (fun r => elemE B i sgn r i *
          (if j = i then -B r i else B r j + B r i * posPart (sgn * B i j))) =
        finSum (fun r => (if r = i then (-1 : Int) else 0) *
          (if j = i then -B r i else B r j + B r i * posPart (sgn * B i j))) :=
      finSum_congr (fun r => by simp [elemE])
    rw [hsum]
    rw [finSum_single i (-1) (fun r => if j = i then -B r i else B r j + B r i * posPart (sgn * B i j))]
    by_cases hji : j = i
    · subst hji; simp [hBkk]
    · simp [hji, hBkk]
  · have hsum : finSum (fun r => elemE B k sgn r i *
          (if j = k then -B r k else B r j + B r k * posPart (sgn * B k j))) =
        finSum (fun r =>
          (if r = i then (1 : Int) else 0) *
            (if j = k then -B r k else B r j + B r k * posPart (sgn * B k j)) +
          (if r = k then posPart (sgn * B k i) else 0) *
            (if j = k then -B r k else B r j + B r k * posPart (sgn * B k j))) :=
      finSum_congr (fun r => by simp [elemE, hik, Int.add_mul])
    rw [hsum, finSum_add]
    rw [finSum_single i 1 (fun r => if j = k then -B r k else B r j + B r k * posPart (sgn * B k j))]
    rw [finSum_single k (posPart (sgn * B k i)) (fun r => if j = k then -B r k else B r j + B r k * posPart (sgn * B k j))]
    by_cases hjk : j = k
    · subst hjk
      simp [hik, hBkk]
    · have hikj : ¬(i = k ∨ j = k) := fun h => h.elim hik hjk
      rw [if_neg hjk, if_neg hikj]
      have h1 : 1 * (B i j + B i k * posPart (sgn * B k j)) = B i j + B i k * posPart (sgn * B k j) := by omega
      rw [h1, hBkk]
      have hskew_ik : B i k = -B k i := by have := hskew k i; omega
      rw [hskew_ik]
      have hid := posPart_skew_identity sgn (B k i) (B k j) hsgn
      grind

lemma mutateSeq_inv {n : Nat} (B₀ : Fin n → Fin n → Int) (hskew₀ : IsSkewSymm B₀) :
    ∀ (ks : List (Fin n)) (B C G : Fin n → Fin n → Int),
      IsSkewSymm B →
      matMul (matMul (matTranspose C) B₀) C = B →
      matMul C G = idMat n →
      matMul G C = idMat n →
      IsSignCoherentSeq B C ks →
      let res := mutateSeq B C ks
      matMul (matMul (matTranspose res.2) B₀) res.2 = res.1 ∧
      (∃ G' : Fin n → Fin n → Int, matMul res.2 G' = idMat n ∧ matMul G' res.2 = idMat n) := by
  intro ks
  induction ks with
  | nil =>
    intro B C G _ hdual hCG hGC _
    exact ⟨hdual, G, hCG, hGC⟩
  | cons k ks ih =>
    intro B C G hskew hdual hCG hGC hsc
    rcases hsc with ⟨hcol, hsc_rest⟩
    have hsgn_ex : ∃ sgn : Int, (sgn = 1 ∨ sgn = -1) ∧ ∀ i : Fin n, 0 ≤ sgn * C i k := by
      rcases hcol with hpos | hneg
      · exact ⟨1, Or.inl rfl, fun i => by have := hpos i; omega⟩
      · exact ⟨-1, Or.inr rfl, fun i => by have := hneg i; omega⟩
    rcases hsgn_ex with ⟨sgn, hsgn, hcol_sgn⟩
    let E := elemE B k sgn
    have hEsq : matMul E E = idMat n := elemE_sq B k sgn
    have hC' : mutateC B C k = matMul C E := mutateC_eq_mul_elemE B C k sgn hsgn hcol_sgn
    have hB' : mutateB B k = matMul (matMul (matTranspose E) B) E :=
      (mutateB_eq_congr_elemE B hskew k sgn hsgn).symm
    have hskew' : IsSkewSymm (mutateB B k) := mutateB_skew B hskew k
    have hCG' : matMul (mutateC B C k) (matMul E G) = idMat n := by
      rw [hC', matMul_assoc, ← matMul_assoc E E G, hEsq, matMul_id_left, hCG]
    have hGC' : matMul (matMul E G) (mutateC B C k) = idMat n := by
      rw [hC', matMul_assoc, ← matMul_assoc G C E, hGC, matMul_id_left, hEsq]
    have hdual' : matMul (matMul (matTranspose (mutateC B C k)) B₀) (mutateC B C k) = mutateB B k := by
      calc
        matMul (matMul (matTranspose (mutateC B C k)) B₀) (mutateC B C k)
          = matMul (matMul (matMul (matTranspose E) (matTranspose C)) B₀) (matMul C E) := by
              rw [hC', matTranspose_mul]
        _ = matMul (matMul (matTranspose E) (matMul (matTranspose C) B₀)) (matMul C E) := by
              rw [matMul_assoc (matTranspose E) (matTranspose C) B₀]
        _ = matMul (matMul (matTranspose E) (matMul (matMul (matTranspose C) B₀) C)) E := by
              rw [← matMul_assoc (matMul (matTranspose E) (matMul (matTranspose C) B₀)) C E]
              rw [matMul_assoc (matTranspose E) (matMul (matTranspose C) B₀) C]
        _ = matMul (matMul (matTranspose E) B) E := by rw [hdual]
        _ = mutateB B k := hB'.symm
    exact ih (mutateB B k) (mutateC B C k) (matMul E G) hskew' hdual' hCG' hGC' hsc_rest

-- Section 3: Explicit D_n realization of cycleB (Part 2)

def stepB (n t : Nat) : Fin n → Fin n → Int :=
  fun i j =>
    if t = 0 then cycleB n i j
    else
      ((if i.val + 1 = j.val ∧ j.val < t then 1 else 0) -
       (if j.val + 1 = i.val ∧ i.val < t then 1 else 0)) +
      ((if i.val = t ∧ j.val + 1 = t then 1 else 0) -
       (if j.val = t ∧ i.val + 1 = t then 1 else 0)) +
      ((if i.val + 1 = j.val ∧ t ≤ i.val then 1 else 0) -
       (if j.val + 1 = i.val ∧ t ≤ j.val then 1 else 0)) +
      ((if i.val + 1 = t ∧ j.val + 1 = n then 1 else 0) -
       (if j.val + 1 = t ∧ i.val + 1 = n then 1 else 0)) +
      ((if i.val + 1 = n ∧ j.val = t then 1 else 0) -
       (if j.val + 1 = n ∧ i.val = t then 1 else 0))

def stepC (n t : Nat) : Fin n → Fin n → Int :=
  fun i j =>
    if t = 0 then (if i = j then 1 else 0)
    else if j.val + 1 < t then (if i.val = j.val + 1 then 1 else 0)
    else if j.val + 1 = t then (if i.val < t then -1 else 0)
    else if j.val = t then (if i.val ≤ t then 1 else 0)
    else (if i = j then 1 else 0)

def prefixList (n : Nat) : Nat → List (Fin n)
  | 0 => []
  | t + 1 => if h : t < n then prefixList n t ++ [⟨t, h⟩] else []

lemma prefixList_length (n t : Nat) (ht : t ≤ n) :
    (prefixList n t).length = t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    have hk : k < n := by omega
    simp [prefixList, hk, ih (by omega)]

lemma mutateSeq_append {n : Nat} (B C : Fin n → Fin n → Int) (ks₁ ks₂ : List (Fin n)) :
    mutateSeq B C (ks₁ ++ ks₂) =
      let r := mutateSeq B C ks₁
      mutateSeq r.1 r.2 ks₂ := by
  induction ks₁ generalizing B C with
  | nil => rfl
  | cons k ks₁ ih => exact ih (mutateB B k) (mutateC B C k)

lemma isSignCoherentSeq_append {n : Nat} (B C : Fin n → Fin n → Int) (ks₁ ks₂ : List (Fin n)) :
    IsSignCoherentSeq B C (ks₁ ++ ks₂) ↔
      IsSignCoherentSeq B C ks₁ ∧
      IsSignCoherentSeq (mutateSeq B C ks₁).1 (mutateSeq B C ks₁).2 ks₂ := by
  induction ks₁ generalizing B C with
  | nil => simp [IsSignCoherentSeq, mutateSeq]
  | cons k ks₁ ih =>
    simp only [List.cons_append, IsSignCoherentSeq, mutateSeq]
    rw [ih (mutateB B k) (mutateC B C k)]
    exact and_assoc.symm

lemma stepC_col_t_nonneg (n t : Nat) (ht : t < n) (i : Fin n) :
    0 ≤ stepC n t i ⟨t, ht⟩ := by
  simp only [stepC]
  split_ifs <;> omega

lemma posPart_neg_mul {x y : Int} (hx : 0 ≤ x) : posPart (-x) * y = 0 := by
  have h0 : posPart (-x) = 0 := by simp only [posPart]; split_ifs <;> omega
  rw [h0, Int.zero_mul]

lemma posPart_of_nonneg {x : Int} (hx : 0 ≤ x) : posPart x = x := by
  simp only [posPart, if_pos hx]

lemma cycleB_row0 (n : Nat) (hn : 3 ≤ n) (j : Fin n) :
    cycleB n ⟨0, by omega⟩ j =
      (if j.val = 1 then 1 else 0) - (if j.val + 1 = n then 1 else 0) := by
  simp only [cycleB]
  have hj := j.isLt
  have h1 : (0 + 1) % n = j.val ↔ j.val = 1 := by
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have h2 : (j.val + 1) % n = 0 ↔ j.val + 1 = n := by
    by_cases h : j.val + 1 = n
    · simp [h]
    · have hlt : j.val + 1 < n := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
  simp [h1, h2]

lemma cycleB_col0 (n : Nat) (hn : 3 ≤ n) (i : Fin n) :
    cycleB n i ⟨0, by omega⟩ =
      (if i.val + 1 = n then 1 else 0) - (if i.val = 1 then 1 else 0) := by
  simp only [cycleB]
  have hi := i.isLt
  have h1 : (i.val + 1) % n = 0 ↔ i.val + 1 = n := by
    by_cases h : i.val + 1 = n
    · simp [h]
    · have hlt : i.val + 1 < n := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
  have h2 : (0 + 1) % n = i.val ↔ i.val = 1 := by
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  simp [h1, h2]

lemma stepB_row_t (n t : Nat) (ht : t + 3 ≤ n) (j : Fin n) :
    stepB n t ⟨t, by omega⟩ j =
      if t = 0 then (if j.val = 1 then 1 else 0) - (if j.val + 1 = n then 1 else 0)
      else (if j.val + 1 = t then 1 else 0) + (if j.val = t + 1 then 1 else 0) -
        (if j.val + 1 = n then 1 else 0) := by
  by_cases ht0 : t = 0
  · subst ht0
    simp only [stepB, if_pos rfl]
    exact cycleB_row0 n (by omega) j
  · dsimp only [stepB]
    rw [if_neg ht0]
    have hj := j.isLt
    have c1 : ((if (⟨t, by omega⟩ : Fin n).val + 1 = j.val ∧ j.val < t then (1 : Int) else 0) -
        (if j.val + 1 = (⟨t, by omega⟩ : Fin n).val ∧ (⟨t, by omega⟩ : Fin n).val < t then 1 else 0)) = 0 := by
      dsimp only; split_ifs <;> omega
    have c2 : ((if (⟨t, by omega⟩ : Fin n).val = t ∧ j.val + 1 = t then (1 : Int) else 0) -
        (if j.val = t ∧ (⟨t, by omega⟩ : Fin n).val + 1 = t then 1 else 0)) =
        if j.val + 1 = t then 1 else 0 := by
      dsimp only; split_ifs <;> omega
    have c3 : ((if (⟨t, by omega⟩ : Fin n).val + 1 = j.val ∧ t ≤ (⟨t, by omega⟩ : Fin n).val then (1 : Int) else 0) -
        (if j.val + 1 = (⟨t, by omega⟩ : Fin n).val ∧ t ≤ j.val then 1 else 0)) =
        if j.val = t + 1 then 1 else 0 := by
      dsimp only; split_ifs <;> omega
    have c4 : ((if (⟨t, by omega⟩ : Fin n).val + 1 = t ∧ j.val + 1 = n then (1 : Int) else 0) -
        (if j.val + 1 = t ∧ (⟨t, by omega⟩ : Fin n).val + 1 = n then 1 else 0)) = 0 := by
      dsimp only; split_ifs <;> omega
    have c5 : ((if (⟨t, by omega⟩ : Fin n).val + 1 = n ∧ j.val = t then (1 : Int) else 0) -
        (if j.val + 1 = n ∧ (⟨t, by omega⟩ : Fin n).val = t then 1 else 0)) =
        -(if j.val + 1 = n then 1 else 0) := by
      dsimp only; split_ifs <;> omega
    rw [c1, c2, c3, c4, c5]
    omega

lemma stepB_col_t (n t : Nat) (ht : t + 3 ≤ n) (i : Fin n) :
    stepB n t i ⟨t, by omega⟩ =
      if t = 0 then (if i.val + 1 = n then 1 else 0) - (if i.val = 1 then 1 else 0)
      else (if i.val + 1 = n then 1 else 0) - (if i.val + 1 = t then 1 else 0) -
        (if i.val = t + 1 then 1 else 0) := by
  by_cases ht0 : t = 0
  · subst ht0
    simp only [stepB, if_pos rfl]
    exact cycleB_col0 n (by omega) i
  · dsimp only [stepB]
    rw [if_neg ht0]
    have hi := i.isLt
    have c1 : ((if i.val + 1 = (⟨t, by omega⟩ : Fin n).val ∧ (⟨t, by omega⟩ : Fin n).val < t then (1 : Int) else 0) -
        (if (⟨t, by omega⟩ : Fin n).val + 1 = i.val ∧ i.val < t then 1 else 0)) = 0 := by
      dsimp only; split_ifs <;> omega
    have c2 : ((if i.val = t ∧ (⟨t, by omega⟩ : Fin n).val + 1 = t then (1 : Int) else 0) -
        (if (⟨t, by omega⟩ : Fin n).val = t ∧ i.val + 1 = t then 1 else 0)) =
        -(if i.val + 1 = t then 1 else 0) := by
      dsimp only; split_ifs <;> omega
    have c3 : ((if i.val + 1 = (⟨t, by omega⟩ : Fin n).val ∧ t ≤ i.val then (1 : Int) else 0) -
        (if (⟨t, by omega⟩ : Fin n).val + 1 = i.val ∧ t ≤ (⟨t, by omega⟩ : Fin n).val then 1 else 0)) =
        -(if i.val = t + 1 then 1 else 0) := by
      dsimp only; split_ifs <;> omega
    have c4 : ((if i.val + 1 = t ∧ (⟨t, by omega⟩ : Fin n).val + 1 = n then (1 : Int) else 0) -
        (if (⟨t, by omega⟩ : Fin n).val + 1 = t ∧ i.val + 1 = n then 1 else 0)) = 0 := by
      dsimp only; split_ifs <;> omega
    have c5 : ((if i.val + 1 = n ∧ (⟨t, by omega⟩ : Fin n).val = t then (1 : Int) else 0) -
        (if (⟨t, by omega⟩ : Fin n).val + 1 = n ∧ i.val = t then 1 else 0)) =
        if i.val + 1 = n then 1 else 0 := by
      dsimp only; split_ifs <;> omega
    rw [c1, c2, c3, c4, c5]
    omega

lemma stepB_succ (n t : Nat) (ht : t + 3 ≤ n) :
    mutateB (stepB n t) ⟨t, by omega⟩ = stepB n (t + 1) := by
  funext i j
  have hi := i.isLt
  have hj := j.isLt
  by_cases hik : i = ⟨t, by omega⟩ ∨ j = ⟨t, by omega⟩
  · simp only [mutateB, if_pos hik]
    rcases hik with hik_i | hik_j
    · rw [hik_i, stepB_row_t n t ht j]
      dsimp only [stepB]
      rw [if_neg (Nat.succ_ne_zero t)]
      have c1 : ((if (⟨t, by omega⟩ : Fin n).val + 1 = j.val ∧ j.val < t + 1 then (1 : Int) else 0) -
          (if j.val + 1 = (⟨t, by omega⟩ : Fin n).val ∧ (⟨t, by omega⟩ : Fin n).val < t + 1 then 1 else 0)) =
          -(if j.val + 1 = t then 1 else 0) := by dsimp only; split_ifs <;> omega
      have c2 : ((if (⟨t, by omega⟩ : Fin n).val = t + 1 ∧ j.val + 1 = t + 1 then (1 : Int) else 0) -
          (if j.val = t + 1 ∧ (⟨t, by omega⟩ : Fin n).val + 1 = t + 1 then 1 else 0)) =
          -(if j.val = t + 1 then 1 else 0) := by dsimp only; split_ifs <;> omega
      have c3 : ((if (⟨t, by omega⟩ : Fin n).val + 1 = j.val ∧ t + 1 ≤ (⟨t, by omega⟩ : Fin n).val then (1 : Int) else 0) -
          (if j.val + 1 = (⟨t, by omega⟩ : Fin n).val ∧ t + 1 ≤ j.val then 1 else 0)) = 0 := by
        dsimp only; split_ifs <;> omega
      have c4 : ((if (⟨t, by omega⟩ : Fin n).val + 1 = t + 1 ∧ j.val + 1 = n then (1 : Int) else 0) -
          (if j.val + 1 = t + 1 ∧ (⟨t, by omega⟩ : Fin n).val + 1 = n then 1 else 0)) =
          if j.val + 1 = n then 1 else 0 := by dsimp only; split_ifs <;> omega
      have c5 : ((if (⟨t, by omega⟩ : Fin n).val + 1 = n ∧ j.val = t + 1 then (1 : Int) else 0) -
          (if j.val + 1 = n ∧ (⟨t, by omega⟩ : Fin n).val = t + 1 then 1 else 0)) = 0 := by
        dsimp only; split_ifs <;> omega
      rw [c1, c2, c3, c4, c5]
      split_ifs <;> omega
    · rw [hik_j, stepB_col_t n t ht i]
      dsimp only [stepB]
      rw [if_neg (Nat.succ_ne_zero t)]
      have c1 : ((if i.val + 1 = (⟨t, by omega⟩ : Fin n).val ∧ (⟨t, by omega⟩ : Fin n).val < t + 1 then (1 : Int) else 0) -
          (if (⟨t, by omega⟩ : Fin n).val + 1 = i.val ∧ i.val < t + 1 then 1 else 0)) =
          if i.val + 1 = t then 1 else 0 := by dsimp only; split_ifs <;> omega
      have c2 : ((if i.val = t + 1 ∧ (⟨t, by omega⟩ : Fin n).val + 1 = t + 1 then (1 : Int) else 0) -
          (if (⟨t, by omega⟩ : Fin n).val = t + 1 ∧ i.val + 1 = t + 1 then 1 else 0)) =
          if i.val = t + 1 then 1 else 0 := by dsimp only; split_ifs <;> omega
      have c3 : ((if i.val + 1 = (⟨t, by omega⟩ : Fin n).val ∧ t + 1 ≤ i.val then (1 : Int) else 0) -
          (if (⟨t, by omega⟩ : Fin n).val + 1 = i.val ∧ t + 1 ≤ (⟨t, by omega⟩ : Fin n).val then 1 else 0)) = 0 := by
        dsimp only; split_ifs <;> omega
      have c4 : ((if i.val + 1 = t + 1 ∧ (⟨t, by omega⟩ : Fin n).val + 1 = n then (1 : Int) else 0) -
          (if (⟨t, by omega⟩ : Fin n).val + 1 = t + 1 ∧ i.val + 1 = n then 1 else 0)) =
          -(if i.val + 1 = n then 1 else 0) := by dsimp only; split_ifs <;> omega
      have c5 : ((if i.val + 1 = n ∧ (⟨t, by omega⟩ : Fin n).val = t + 1 then (1 : Int) else 0) -
          (if (⟨t, by omega⟩ : Fin n).val + 1 = n ∧ i.val = t + 1 then 1 else 0)) = 0 := by
        dsimp only; split_ifs <;> omega
      rw [c1, c2, c3, c4, c5]
      split_ifs <;> omega
  · have hit : i.val ≠ t := fun h => hik (Or.inl (Fin.ext h))
    have hjt : j.val ≠ t := fun h => hik (Or.inr (Fin.ext h))
    simp only [mutateB, if_neg hik]
    rw [stepB_col_t n t ht i, stepB_row_t n t ht j]
    by_cases ht0 : t = 0
    · subst ht0
      dsimp only [stepB, cycleB]
      rw [if_pos rfl, if_pos rfl, if_pos rfl, if_neg (Nat.succ_ne_zero 0)]
      have hi1 : (i.val + 1) % n = j.val ↔ (i.val + 1 = j.val ∨ (i.val + 1 = n ∧ j.val = 0)) := by
        by_cases h : i.val + 1 = n
        · simp [h]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hj1 : (j.val + 1) % n = i.val ↔ (j.val + 1 = i.val ∨ (j.val + 1 = n ∧ i.val = 0)) := by
        by_cases h : j.val + 1 = n
        · simp [h]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp only [hi1, hj1]
      have h0i : ¬(i.val = 0) := hit
      have h0j : ¬(j.val = 0) := hjt
      simp only [h0i, h0j, and_false, or_false]
      have hc1 : (if i.val + 1 = j.val ∧ j.val < 0 + 1 then (1 : Int) else 0) -
          (if j.val + 1 = i.val ∧ i.val < 0 + 1 then 1 else 0) = 0 := by split_ifs <;> omega
      have hc2 : (if i.val = 0 + 1 ∧ j.val + 1 = 0 + 1 then (1 : Int) else 0) -
          (if j.val = 0 + 1 ∧ i.val + 1 = 0 + 1 then 1 else 0) = 0 := by split_ifs <;> omega
      have hc3 : (if i.val + 1 = j.val ∧ 0 + 1 ≤ i.val then (1 : Int) else 0) -
          (if j.val + 1 = i.val ∧ 0 + 1 ≤ j.val then 1 else 0) =
          (if i.val + 1 = j.val then 1 else 0) - (if j.val + 1 = i.val then 1 else 0) := by
        split_ifs <;> omega
      have hc4 : (if i.val + 1 = 0 + 1 ∧ j.val + 1 = n then (1 : Int) else 0) -
          (if j.val + 1 = 0 + 1 ∧ i.val + 1 = n then 1 else 0) = 0 := by split_ifs <;> omega
      have hc5 : (if i.val + 1 = n ∧ j.val = 0 + 1 then (1 : Int) else 0) -
          (if j.val + 1 = n ∧ i.val = 0 + 1 then 1 else 0) =
          (if i.val + 1 = n ∧ j.val = 1 then 1 else 0) - (if j.val + 1 = n ∧ i.val = 1 then 1 else 0) := by
        split_ifs <;> omega
      have hp_i : posPart ((if i.val + 1 = n then (1 : Int) else 0) - (if i.val = 1 then 1 else 0)) =
          if i.val + 1 = n then 1 else 0 := by simp only [posPart]; split_ifs <;> omega
      have hm_i : posPart (-((if i.val + 1 = n then (1 : Int) else 0) - (if i.val = 1 then 1 else 0))) =
          if i.val = 1 then 1 else 0 := by simp only [posPart]; split_ifs <;> omega
      have hp_j : posPart ((if j.val = 1 then (1 : Int) else 0) - (if j.val + 1 = n then 1 else 0)) =
          if j.val = 1 then 1 else 0 := by simp only [posPart]; split_ifs <;> omega
      have hm_j : posPart (-((if j.val = 1 then (1 : Int) else 0) - (if j.val + 1 = n then 1 else 0))) =
          if j.val + 1 = n then 1 else 0 := by simp only [posPart]; split_ifs <;> omega
      rw [hc1, hc2, hc3, hc4, hc5, hp_i, hm_i, hp_j, hm_j]
      have hdiff0 :
          (if i.val + 1 = n then (1 : Int) else 0) * (if j.val = 1 then 1 else 0) -
          (if i.val = 1 then 1 else 0) * (if j.val + 1 = n then 1 else 0) =
          (if i.val + 1 = n ∧ j.val = 1 then 1 else 0) -
          (if j.val + 1 = n ∧ i.val = 1 then 1 else 0) := by
        by_cases hin : i.val + 1 = n <;> by_cases hjn : j.val + 1 = n
        · rw [if_pos hin, if_pos hjn]; split_ifs <;> omega
        · rw [if_pos hin, if_neg hjn]; split_ifs <;> omega
        · rw [if_neg hin, if_pos hjn]; split_ifs <;> omega
        · rw [if_neg hin, if_neg hjn]; split_ifs <;> omega
      omega
    · dsimp only [stepB]
      rw [if_neg ht0, if_neg (Nat.succ_ne_zero t), if_neg ht0, if_neg ht0]
      have c1 : ((if i.val + 1 = j.val ∧ j.val < t + 1 then (1 : Int) else 0) -
          (if j.val + 1 = i.val ∧ i.val < t + 1 then 1 else 0)) =
          ((if i.val + 1 = j.val ∧ j.val < t then 1 else 0) -
          (if j.val + 1 = i.val ∧ i.val < t then 1 else 0)) := by split_ifs <;> omega
      have c2 : (if i.val = t ∧ j.val + 1 = t then (1 : Int) else 0) -
          (if j.val = t ∧ i.val + 1 = t then 1 else 0) = 0 := by split_ifs <;> omega
      have c3 : (if i.val = t + 1 ∧ j.val + 1 = t + 1 then (1 : Int) else 0) -
          (if j.val = t + 1 ∧ i.val + 1 = t + 1 then 1 else 0) = 0 := by split_ifs <;> omega
      have c4 : ((if i.val + 1 = j.val ∧ t + 1 ≤ i.val then (1 : Int) else 0) -
          (if j.val + 1 = i.val ∧ t + 1 ≤ j.val then 1 else 0)) =
          ((if i.val + 1 = j.val ∧ t ≤ i.val then 1 else 0) -
          (if j.val + 1 = i.val ∧ t ≤ j.val then 1 else 0)) := by split_ifs <;> omega
      have c5 : (if i.val + 1 = t + 1 ∧ j.val + 1 = n then (1 : Int) else 0) -
          (if j.val + 1 = t + 1 ∧ i.val + 1 = n then 1 else 0) = 0 := by split_ifs <;> omega
      have c6 : (if i.val + 1 = n ∧ j.val = t then (1 : Int) else 0) -
          (if j.val + 1 = n ∧ i.val = t then 1 else 0) = 0 := by split_ifs <;> omega
      have hp_i : posPart ((if i.val + 1 = n then (1 : Int) else 0) -
          (if i.val + 1 = t then 1 else 0) - (if i.val = t + 1 then 1 else 0)) =
          if i.val + 1 = n then 1 else 0 := by simp only [posPart]; split_ifs <;> omega
      have hm_i : posPart (-((if i.val + 1 = n then (1 : Int) else 0) -
          (if i.val + 1 = t then 1 else 0) - (if i.val = t + 1 then 1 else 0))) =
          (if i.val + 1 = t then 1 else 0) + (if i.val = t + 1 then 1 else 0) := by
        simp only [posPart]; split_ifs <;> omega
      have hp_j : posPart ((if j.val + 1 = t then (1 : Int) else 0) +
          (if j.val = t + 1 then 1 else 0) - (if j.val + 1 = n then 1 else 0)) =
          (if j.val + 1 = t then 1 else 0) + (if j.val = t + 1 then 1 else 0) := by
        simp only [posPart]; split_ifs <;> omega
      have hm_j : posPart (-((if j.val + 1 = t then (1 : Int) else 0) +
          (if j.val = t + 1 then 1 else 0) - (if j.val + 1 = n then 1 else 0))) =
          if j.val + 1 = n then 1 else 0 := by simp only [posPart]; split_ifs <;> omega
      rw [c1, c2, c3, c4, c5, c6, hp_i, hm_i, hp_j, hm_j]
      have hdiff :
          ((if i.val + 1 = t ∧ j.val + 1 = n then (1 : Int) else 0) -
           (if j.val + 1 = t ∧ i.val + 1 = n then 1 else 0)) + 0 +
          (if i.val + 1 = n then 1 else 0) *
            ((if j.val + 1 = t then 1 else 0) + (if j.val = t + 1 then 1 else 0)) -
          ((if i.val + 1 = t then 1 else 0) + (if i.val = t + 1 then 1 else 0)) *
            (if j.val + 1 = n then 1 else 0) =
          0 + ((if i.val + 1 = n ∧ j.val = t + 1 then 1 else 0) -
               (if j.val + 1 = n ∧ i.val = t + 1 then 1 else 0)) := by
        by_cases hin : i.val + 1 = n <;> by_cases hjn : j.val + 1 = n
        · rw [if_pos hin, if_pos hjn, if_neg (by omega : ¬(i.val + 1 = t)),
              if_neg (by omega : ¬(i.val = t + 1)), if_neg (by omega : ¬(j.val + 1 = t)),
              if_neg (by omega : ¬(j.val = t + 1)),
              if_neg (by omega : ¬(i.val + 1 = t ∧ j.val + 1 = n)),
              if_neg (by omega : ¬(j.val + 1 = t ∧ i.val + 1 = n)),
              if_neg (by omega : ¬(i.val + 1 = n ∧ j.val = t + 1)),
              if_neg (by omega : ¬(j.val + 1 = n ∧ i.val = t + 1))]
          omega
        · rw [if_pos hin, if_neg hjn, if_neg (by omega : ¬(i.val + 1 = t)),
              if_neg (by omega : ¬(i.val = t + 1)),
              if_neg (by omega : ¬(i.val + 1 = t ∧ j.val + 1 = n)),
              if_neg (by omega : ¬(j.val + 1 = n ∧ i.val = t + 1))]
          split_ifs <;> omega
        · rw [if_neg hin, if_pos hjn, if_neg (by omega : ¬(j.val + 1 = t)),
              if_neg (by omega : ¬(j.val = t + 1)),
              if_neg (by omega : ¬(j.val + 1 = t ∧ i.val + 1 = n)),
              if_neg (by omega : ¬(i.val + 1 = n ∧ j.val = t + 1))]
          split_ifs <;> omega
        · rw [if_neg hin, if_neg hjn,
              if_neg (by omega : ¬(i.val + 1 = t ∧ j.val + 1 = n)),
              if_neg (by omega : ¬(j.val + 1 = t ∧ i.val + 1 = n)),
              if_neg (by omega : ¬(i.val + 1 = n ∧ j.val = t + 1)),
              if_neg (by omega : ¬(j.val + 1 = n ∧ i.val = t + 1))]
          omega
      omega

lemma stepC_succ (n t : Nat) (ht : t + 3 ≤ n) :
    mutateC (stepB n t) (stepC n t) ⟨t, by omega⟩ = stepC n (t + 1) := by
  funext i j
  have hi := i.isLt
  have hj := j.isLt
  simp only [mutateC]
  by_cases hjt : j = ⟨t, by omega⟩
  · have hjt_val : j.val = t := congrArg Fin.val hjt
    rw [if_pos hjt]
    dsimp only [stepC]
    rw [if_neg (Nat.succ_ne_zero t)]
    by_cases ht0 : t = 0
    · subst ht0
      rw [if_pos rfl, if_neg (by omega : ¬(j.val + 1 < 0 + 1)),
          if_pos (by omega : j.val + 1 = 0 + 1)]
      split_ifs <;> omega
    · rw [if_neg ht0, if_neg (by omega : ¬(j.val + 1 < t)),
          if_neg (by omega : ¬(j.val + 1 = t)), if_pos hjt_val,
          if_neg (by omega : ¬(j.val + 1 < t + 1)), if_pos (by omega : j.val + 1 = t + 1)]
      split_ifs <;> omega
  · have hjt_val : j.val ≠ t := fun h => hjt (Fin.ext h)
    rw [if_neg hjt, stepB_row_t n t ht j]
    have hct : 0 ≤ stepC n t i ⟨t, by omega⟩ := stepC_col_t_nonneg n t (by omega) i
    rw [posPart_of_nonneg hct, posPart_neg_mul hct, Int.sub_zero]
    by_cases ht0 : t = 0
    · subst ht0
      have hc0 : stepC n 0 i ⟨0, by omega⟩ = if i.val = 0 then 1 else 0 := by
        dsimp only [stepC]; rw [if_pos rfl]; simp only [Fin.ext_iff]
      have hcj : stepC n 0 i j = if i.val = j.val then 1 else 0 := by
        dsimp only [stepC]; rw [if_pos rfl]; simp only [Fin.ext_iff]
      rw [if_pos rfl, hc0, hcj]
      simp only [stepC, if_neg (Nat.succ_ne_zero 0)]
      rw [if_neg (by omega : ¬(j.val + 1 < 0 + 1)), if_neg (by omega : ¬(j.val + 1 = 0 + 1))]
      by_cases hj1 : j.val = 1
      · rw [if_pos hj1, if_pos (by omega : j.val = 0 + 1), if_neg (by omega : ¬(j.val + 1 = n))]
        have hp : posPart (1 - 0) = 1 := by simp [posPart]
        rw [hp]
        split_ifs <;> omega
      · rw [if_neg hj1, if_neg (by omega : ¬(j.val = 0 + 1))]
        have hp : posPart (0 - (if j.val + 1 = n then (1 : Int) else 0)) = 0 := by
          simp only [posPart]; split_ifs <;> omega
        rw [hp, Int.mul_zero, Int.add_zero]
        simp only [Fin.ext_iff]
    · have hct_val : stepC n t i ⟨t, by omega⟩ = if i.val ≤ t then 1 else 0 := by
        dsimp only [stepC]
        rw [if_neg ht0,
            if_neg (by dsimp; omega : ¬((⟨t, by omega⟩ : Fin n).val + 1 < t)),
            if_neg (by dsimp; omega : ¬((⟨t, by omega⟩ : Fin n).val + 1 = t)),
            if_pos (by rfl : (⟨t, by omega⟩ : Fin n).val = t)]
      rw [if_neg ht0, hct_val]
      simp only [stepC, if_neg ht0, if_neg (Nat.succ_ne_zero t), Fin.ext_iff]
      by_cases hj_tm1 : j.val + 1 = t
      · have hp : posPart ((if j.val + 1 = t then (1 : Int) else 0) +
            (if j.val = t + 1 then 1 else 0) - (if j.val + 1 = n then 1 else 0)) = 1 := by
          rw [if_pos hj_tm1, if_neg (by omega), if_neg (by omega)]
          simp [posPart]
        rw [hp, Int.mul_one, if_neg (by omega : ¬(j.val + 1 < t)), if_pos hj_tm1,
            if_pos (by omega : j.val + 1 < t + 1)]
        split_ifs <;> omega
      · by_cases hj_tp1 : j.val = t + 1
        · have hp : posPart ((if j.val + 1 = t then (1 : Int) else 0) +
              (if j.val = t + 1 then 1 else 0) - (if j.val + 1 = n then 1 else 0)) = 1 := by
            rw [if_neg hj_tm1, if_pos hj_tp1, if_neg (by omega)]
            simp [posPart]
          rw [hp, Int.mul_one, if_neg (by omega : ¬(j.val + 1 < t)), if_neg hj_tm1,
              if_neg (by omega : ¬(j.val = t)), if_neg (by omega : ¬(j.val + 1 < t + 1)),
              if_neg (by omega : ¬(j.val + 1 = t + 1)), if_pos hj_tp1]
          split_ifs <;> omega
        · have hp : posPart ((if j.val + 1 = t then (1 : Int) else 0) +
              (if j.val = t + 1 then 1 else 0) - (if j.val + 1 = n then 1 else 0)) = 0 := by
            rw [if_neg hj_tm1, if_neg hj_tp1]
            simp only [posPart]; split_ifs <;> omega
          rw [hp, Int.mul_zero, Int.add_zero]
          by_cases hj_lt : j.val + 1 < t
          · rw [if_pos hj_lt, if_pos (by omega : j.val + 1 < t + 1)]
          · rw [if_neg hj_lt, if_neg hj_tm1, if_neg hjt_val,
                if_neg (by omega : ¬(j.val + 1 < t + 1)), if_neg (by omega : ¬(j.val + 1 = t + 1)),
                if_neg hj_tp1]

lemma mutateSeq_prefixList (n t : Nat) (_hn : 3 ≤ n) (ht : t + 2 ≤ n) :
    IsSignCoherentSeq (cycleB n) (idMat n) (prefixList n t) ∧
    mutateSeq (cycleB n) (idMat n) (prefixList n t) = (stepB n t, stepC n t) := by
  induction t with
  | zero =>
    refine ⟨trivial, ?_⟩
    simp only [prefixList, mutateSeq]
    ext i j
    · simp [stepB]
    · simp [stepC, idMat]
  | succ k ih =>
    have hk2 : k + 2 ≤ n := by omega
    have hk3 : k + 3 ≤ n := by omega
    obtain ⟨hsc, hmut⟩ := ih hk2
    have hkn : k < n := by omega
    simp only [prefixList, dif_pos hkn]
    rw [isSignCoherentSeq_append, mutateSeq_append, hmut]
    refine ⟨⟨hsc, ?_⟩, ?_⟩
    · simp only [IsSignCoherentSeq, IsSignCoherentCol, and_true]
      left
      exact stepC_col_t_nonneg n k hkn
    · simp only [mutateSeq]
      rw [stepB_succ n k hk3, stepC_succ n k hk3]

lemma stepB_final_entry (n : Nat) (hn : 3 ≤ n) (j k : Fin n) :
    stepB n (n - 2) j k =
      (if j.val + 1 = k.val ∧ k.val ≤ n - 3 then 1 else 0) -
      (if k.val + 1 = j.val ∧ j.val ≤ n - 3 then 1 else 0) +
      ((if j.val + 2 = n ∧ k.val + 3 = n then 1 else 0) -
       (if k.val + 2 = n ∧ j.val + 3 = n then 1 else 0)) +
      ((if j.val + 3 = n ∧ k.val + 1 = n then 1 else 0) -
       (if k.val + 3 = n ∧ j.val + 1 = n then 1 else 0)) := by
  have hj := j.isLt
  have hk := k.isLt
  have hne : n - 2 ≠ 0 := by omega
  simp only [stepB, if_neg hne]
  have c1 : (if j.val + 1 = k.val ∧ n - 2 ≤ j.val then (1 : Int) else 0) -
      (if k.val + 1 = n ∧ j.val = n - 2 then 1 else 0) = 0 := by split_ifs <;> omega
  have c2 : (if k.val + 1 = j.val ∧ n - 2 ≤ k.val then (1 : Int) else 0) -
      (if j.val + 1 = n ∧ k.val = n - 2 then 1 else 0) = 0 := by split_ifs <;> omega
  have c3 : (if j.val + 1 = k.val ∧ k.val < n - 2 then (1 : Int) else 0) =
      (if j.val + 1 = k.val ∧ k.val ≤ n - 3 then 1 else 0) := by split_ifs <;> omega
  have c4 : (if k.val + 1 = j.val ∧ j.val < n - 2 then (1 : Int) else 0) =
      (if k.val + 1 = j.val ∧ j.val ≤ n - 3 then 1 else 0) := by split_ifs <;> omega
  have c5 : (if j.val = n - 2 ∧ k.val + 1 = n - 2 then (1 : Int) else 0) =
      (if j.val + 2 = n ∧ k.val + 3 = n then 1 else 0) := by split_ifs <;> omega
  have c6 : (if k.val = n - 2 ∧ j.val + 1 = n - 2 then (1 : Int) else 0) =
      (if k.val + 2 = n ∧ j.val + 3 = n then 1 else 0) := by split_ifs <;> omega
  have c7 : (if j.val + 1 = n - 2 ∧ k.val + 1 = n then (1 : Int) else 0) =
      (if j.val + 3 = n ∧ k.val + 1 = n then 1 else 0) := by split_ifs <;> omega
  have c8 : (if k.val + 1 = n - 2 ∧ j.val + 1 = n then (1 : Int) else 0) =
      (if k.val + 3 = n ∧ j.val + 1 = n then 1 else 0) := by split_ifs <;> omega
  omega

lemma stepB_final_acyclic (n : Nat) (hn : 3 ≤ n) : IsAcyclic (stepB n (n - 2)) := by
  refine ⟨fun i => if i.val + 2 = n then 0 else if i.val + 1 = n then n else i.val + 1, ?_⟩
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  rw [stepB_final_entry n hn i j] at hij
  have hpos : (i.val + 1 = j.val ∧ j.val ≤ n - 3) ∨
      (i.val + 2 = n ∧ j.val + 3 = n) ∨
      (i.val + 3 = n ∧ j.val + 1 = n) := by
    by_contra hnone
    have c1 : (if i.val + 1 = j.val ∧ j.val ≤ n - 3 then (1 : Int) else 0) = 0 :=
      if_neg (fun h => hnone (Or.inl h))
    have c2 : (if i.val + 2 = n ∧ j.val + 3 = n then (1 : Int) else 0) = 0 :=
      if_neg (fun h => hnone (Or.inr (Or.inl h)))
    have c3 : (if i.val + 3 = n ∧ j.val + 1 = n then (1 : Int) else 0) = 0 :=
      if_neg (fun h => hnone (Or.inr (Or.inr h)))
    rw [c1, c2, c3] at hij
    split_ifs at hij <;> omega
  rcases hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · dsimp only; split_ifs <;> omega
  · dsimp only; split_ifs <;> omega
  · dsimp only; split_ifs <;> omega

lemma stepC_entries (n t : Nat) (i j : Fin n) :
    stepC n t i j = -1 ∨ stepC n t i j = 0 ∨ stepC n t i j = 1 := by
  simp only [stepC]
  split_ifs <;> omega

lemma bgzCartan_symm (n : Nat) (i j : Fin n) :
    bgzCartan n i j = bgzCartan n j i := by
  simp only [bgzCartan]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [if_neg hij, if_neg hji]
    split_ifs <;> omega

lemma finSum_bgzCartan_mul (n : Nat) (hn : 3 ≤ n) (i : Fin n) (g : Fin n → Int) :
    finSum (fun r => bgzCartan n i r * g r) =
      2 * g i
      - (if h : 0 < i.val then g ⟨i.val - 1, by omega⟩ else 0)
      - (if h : i.val + 1 < n then g ⟨i.val + 1, h⟩ else 0)
      + (if i.val = 0 then g ⟨n - 1, by omega⟩ else 0)
      + (if i.val + 1 = n then g ⟨0, by omega⟩ else 0) := by
  have hi := i.isLt
  have hdecomp : ∀ r : Fin n, bgzCartan n i r =
      (if r = i then 2 else 0) +
      (if r.val + 1 = i.val then -1 else 0) +
      (if i.val + 1 = r.val then -1 else 0) +
      (if i.val = 0 ∧ r.val + 1 = n then 1 else 0) +
      (if r.val = 0 ∧ i.val + 1 = n then 1 else 0) := by
    intro r
    have hr := r.isLt
    simp only [bgzCartan]
    by_cases hri : r = i
    · subst hri; simp; split_ifs <;> omega
    · have hir : i ≠ r := Ne.symm hri
      simp only [if_neg hri, if_neg hir]
      split_ifs <;> omega
  rw [finSum_congr (fun r => by rw [hdecomp r, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul])]
  rw [finSum_add, finSum_add, finSum_add, finSum_add]
  have t1 : finSum (fun r => (if r = i then (2 : Int) else 0) * g r) = 2 * g i :=
    finSum_single i 2 g
  have t2 : finSum (fun r => (if r.val + 1 = i.val then (-1 : Int) else 0) * g r) =
      -(if h : 0 < i.val then g ⟨i.val - 1, by omega⟩ else 0) := by
    by_cases h : 0 < i.val
    · rw [dif_pos h]
      rw [finSum_congr (g := fun r => if r.val + 1 = i.val then -g r else 0) (fun r => by split_ifs <;> omega)]
      rw [finSum_ite_prop_eq ⟨i.val - 1, by omega⟩ (fun r => by
        constructor
        · intro h1; exact Fin.ext (by dsimp; omega)
        · intro h1; subst h1; dsimp; omega)]
    · rw [dif_neg h]
      rw [finSum_congr (g := fun r => if r.val + 1 = i.val then -g r else 0) (fun r => by split_ifs <;> omega)]
      rw [finSum_ite_prop_false (fun r => by omega)]
      omega
  have t3 : finSum (fun r => (if i.val + 1 = r.val then (-1 : Int) else 0) * g r) =
      -(if h : i.val + 1 < n then g ⟨i.val + 1, h⟩ else 0) := by
    by_cases h : i.val + 1 < n
    · rw [dif_pos h]
      rw [finSum_congr (g := fun r => if i.val + 1 = r.val then -g r else 0) (fun r => by split_ifs <;> omega)]
      rw [finSum_ite_prop_eq ⟨i.val + 1, h⟩ (fun r => by
        constructor
        · intro h1; exact Fin.ext (by dsimp; omega)
        · intro h1; subst h1; rfl)]
    · rw [dif_neg h]
      rw [finSum_congr (g := fun r => if i.val + 1 = r.val then -g r else 0) (fun r => by split_ifs <;> omega)]
      rw [finSum_ite_prop_false (fun r => by have := r.isLt; omega)]
      omega
  have t4 : finSum (fun r => (if i.val = 0 ∧ r.val + 1 = n then (1 : Int) else 0) * g r) =
      (if i.val = 0 then g ⟨n - 1, by omega⟩ else 0) := by
    by_cases h : i.val = 0
    · rw [if_pos h]
      rw [finSum_congr (g := fun r => if i.val = 0 ∧ r.val + 1 = n then g r else 0) (fun r => by split_ifs <;> omega)]
      rw [finSum_ite_prop_eq ⟨n - 1, by omega⟩ (fun r => by
        constructor
        · intro h1; exact Fin.ext (by dsimp; omega)
        · intro h1; subst h1; dsimp; omega)]
    · rw [if_neg h]
      rw [finSum_congr (g := fun r => if i.val = 0 ∧ r.val + 1 = n then g r else 0) (fun r => by split_ifs <;> omega)]
      exact finSum_ite_prop_false (fun r h1 => h h1.1) g
  have t5 : finSum (fun r => (if r.val = 0 ∧ i.val + 1 = n then (1 : Int) else 0) * g r) =
      (if i.val + 1 = n then g ⟨0, by omega⟩ else 0) := by
    by_cases h : i.val + 1 = n
    · rw [if_pos h]
      rw [finSum_congr (g := fun r => if r.val = 0 ∧ i.val + 1 = n then g r else 0) (fun r => by split_ifs <;> omega)]
      rw [finSum_ite_prop_eq ⟨0, by omega⟩ (fun r => by
        constructor
        · intro h1; exact Fin.ext (by dsimp; exact h1.1)
        · intro h1; subst h1; exact ⟨rfl, h⟩)]
    · rw [if_neg h]
      rw [finSum_congr (g := fun r => if r.val = 0 ∧ i.val + 1 = n then g r else 0) (fun r => by split_ifs <;> omega)]
      exact finSum_ite_prop_false (fun r h1 => h h1.2) g
  rw [t1, t2, t3, t4, t5]
  omega

lemma bgz_mul_stepC_col (n : Nat) (hn : 3 ≤ n) (i k : Fin n) :
    matMul (bgzCartan n) (stepC n (n - 2)) i k =
      if hk1 : k.val + 1 < n - 2 then bgzCartan n i ⟨k.val + 1, by omega⟩
      else if k.val + 1 = n - 2 then
        (if i.val = 0 then -1 else 0) + (if i.val + 3 = n then -1 else 0) +
        (if i.val + 2 = n then 1 else 0) + (if i.val + 1 = n then -1 else 0)
      else if k.val = n - 2 then
        (if i.val = 0 then 1 else 0) + (if i.val + 2 = n then 1 else 0)
      else bgzCartan n i ⟨n - 1, by omega⟩ := by
  have hi := i.isLt
  have hk := k.isLt
  have hne : n - 2 ≠ 0 := by omega
  simp only [matMul]
  by_cases h1 : k.val + 1 < n - 2
  · rw [dif_pos h1]
    have hcol : ∀ r : Fin n, stepC n (n - 2) r k = if r = ⟨k.val + 1, by omega⟩ then 1 else 0 := by
      intro r
      simp only [stepC, if_neg hne, if_pos h1]
      by_cases hr : r = ⟨k.val + 1, by omega⟩
      · subst hr; simp
      · have hrval : r.val ≠ k.val + 1 := fun h => hr (Fin.ext h)
        simp [hr, hrval]
    rw [finSum_congr (fun r => by rw [hcol r])]
    rw [finSum_single_right (fun r => bgzCartan n i r) ⟨k.val + 1, by omega⟩ 1]
    omega
  · rw [dif_neg h1]
    by_cases h2 : k.val + 1 = n - 2
    · rw [if_pos h2]
      have hcol : ∀ r : Fin n, stepC n (n - 2) r k = if r.val < n - 2 then -1 else 0 := by
        intro r
        simp only [stepC, if_neg hne, if_neg h1, if_pos h2]
      rw [finSum_congr (fun r => by rw [hcol r])]
      rw [finSum_bgzCartan_mul n hn i (fun r => if r.val < n - 2 then -1 else 0)]
      have hgn1 : (if (⟨n - 1, by omega⟩ : Fin n).val < n - 2 then (-1 : Int) else 0) = 0 := by
        dsimp only; rw [if_neg (by omega)]
      have hg0 : (if (⟨0, by omega⟩ : Fin n).val < n - 2 then (-1 : Int) else 0) = -1 := by
        dsimp only; rw [if_pos (by omega)]
      by_cases hi0 : i.val = 0
      · by_cases hn3 : n = 3
        · subst hn3
          rw [if_pos (by omega : i.val < 3 - 2), dif_neg (by omega : ¬(0 < i.val)),
              dif_pos (by omega : i.val + 1 < 3),
              if_neg (by dsimp; omega : ¬((⟨i.val + 1, _⟩ : Fin 3).val < 3 - 2)),
              if_pos hi0, hgn1, if_neg (by omega : ¬(i.val + 1 = 3)),
              if_pos (by omega : i.val + 3 = 3), if_neg (by omega : ¬(i.val + 2 = 3))]
          omega
        · rw [if_pos (by omega : i.val < n - 2), dif_neg (by omega : ¬(0 < i.val)),
              dif_pos (by omega : i.val + 1 < n),
              if_pos (by dsimp; omega : (⟨i.val + 1, _⟩ : Fin n).val < n - 2),
              if_pos hi0, hgn1, if_neg (by omega : ¬(i.val + 1 = n)),
              if_neg (by omega : ¬(i.val + 3 = n)), if_neg (by omega : ¬(i.val + 2 = n))]
          omega
      · by_cases hi3 : i.val + 3 < n
        · have hi_pos : 0 < i.val := by omega
          have hi_lt : i.val + 1 < n := by omega
          rw [if_pos (by omega : i.val < n - 2), dif_pos hi_pos,
              if_pos (by dsimp; omega : (⟨i.val - 1, _⟩ : Fin n).val < n - 2),
              dif_pos hi_lt,
              if_pos (by dsimp; omega : (⟨i.val + 1, hi_lt⟩ : Fin n).val < n - 2),
              if_neg hi0, if_neg (by omega : ¬(i.val + 1 = n)),
              if_neg (by omega : ¬(i.val + 3 = n)), if_neg (by omega : ¬(i.val + 2 = n))]
          omega
        · by_cases hi3eq : i.val + 3 = n
          · have hi_pos : 0 < i.val := by omega
            have hi_lt : i.val + 1 < n := by omega
            rw [if_pos (by omega : i.val < n - 2), dif_pos hi_pos,
                if_pos (by dsimp; omega : (⟨i.val - 1, _⟩ : Fin n).val < n - 2),
                dif_pos hi_lt,
                if_neg (by dsimp; omega : ¬((⟨i.val + 1, hi_lt⟩ : Fin n).val < n - 2)),
                if_neg hi0, if_neg (by omega : ¬(i.val + 1 = n)),
                if_pos hi3eq, if_neg (by omega : ¬(i.val + 2 = n))]
            omega
          · by_cases hi2 : i.val + 2 = n
            · have hi_pos : 0 < i.val := by omega
              have hi_lt : i.val + 1 < n := by omega
              rw [if_neg (by omega : ¬(i.val < n - 2)), dif_pos hi_pos,
                  if_pos (by dsimp; omega : (⟨i.val - 1, _⟩ : Fin n).val < n - 2),
                  dif_pos hi_lt,
                  if_neg (by dsimp; omega : ¬((⟨i.val + 1, hi_lt⟩ : Fin n).val < n - 2)),
                  if_neg hi0, if_neg (by omega : ¬(i.val + 1 = n)),
                  if_neg (by omega : ¬(i.val + 3 = n)), if_pos hi2]
              omega
            · have hi1 : i.val + 1 = n := by omega
              have hi_pos : 0 < i.val := by omega
              rw [if_neg (by omega : ¬(i.val < n - 2)), dif_pos hi_pos,
                  if_neg (by dsimp; omega : ¬((⟨i.val - 1, _⟩ : Fin n).val < n - 2)),
                  dif_neg (by omega : ¬(i.val + 1 < n)),
                  if_neg hi0, if_pos hi1, hg0,
                  if_neg (by omega : ¬(i.val + 3 = n)), if_neg (by omega : ¬(i.val + 2 = n))]
              omega
    · rw [if_neg h2]
      by_cases h3 : k.val = n - 2
      · rw [if_pos h3]
        have hcol : ∀ r : Fin n, stepC n (n - 2) r k = if r.val ≤ n - 2 then 1 else 0 := by
          intro r
          simp only [stepC, if_neg hne, if_neg h1, if_neg h2, if_pos h3]
        rw [finSum_congr (fun r => by rw [hcol r])]
        rw [finSum_bgzCartan_mul n hn i (fun r => if r.val ≤ n - 2 then 1 else 0)]
        have hgn1 : (if (⟨n - 1, by omega⟩ : Fin n).val ≤ n - 2 then (1 : Int) else 0) = 0 := by
          dsimp only; rw [if_neg (by omega)]
        have hg0 : (if (⟨0, by omega⟩ : Fin n).val ≤ n - 2 then (1 : Int) else 0) = 1 := by
          dsimp only; rw [if_pos (by omega)]
        by_cases hi0 : i.val = 0
        · rw [if_pos (by omega : i.val ≤ n - 2), dif_neg (by omega : ¬(0 < i.val)),
              dif_pos (by omega : i.val + 1 < n),
              if_pos (by dsimp; omega : (⟨i.val + 1, _⟩ : Fin n).val ≤ n - 2),
              if_pos hi0, hgn1, if_neg (by omega : ¬(i.val + 1 = n)),
              if_neg (by omega : ¬(i.val + 2 = n))]
          omega
        · by_cases hi2lt : i.val + 2 < n
          · have hi_pos : 0 < i.val := by omega
            have hi_lt : i.val + 1 < n := by omega
            rw [if_pos (by omega : i.val ≤ n - 2), dif_pos hi_pos,
                if_pos (by dsimp; omega : (⟨i.val - 1, _⟩ : Fin n).val ≤ n - 2),
                dif_pos hi_lt,
                if_pos (by dsimp; omega : (⟨i.val + 1, hi_lt⟩ : Fin n).val ≤ n - 2),
                if_neg hi0, if_neg (by omega : ¬(i.val + 1 = n)),
                if_neg (by omega : ¬(i.val + 2 = n))]
            omega
          · by_cases hi2 : i.val + 2 = n
            · have hi_pos : 0 < i.val := by omega
              have hi_lt : i.val + 1 < n := by omega
              rw [if_pos (by omega : i.val ≤ n - 2), dif_pos hi_pos,
                  if_pos (by dsimp; omega : (⟨i.val - 1, _⟩ : Fin n).val ≤ n - 2),
                  dif_pos hi_lt,
                  if_neg (by dsimp; omega : ¬((⟨i.val + 1, hi_lt⟩ : Fin n).val ≤ n - 2)),
                  if_neg hi0, if_neg (by omega : ¬(i.val + 1 = n)),
                  if_pos hi2]
              omega
            · have hi1 : i.val + 1 = n := by omega
              have hi_pos : 0 < i.val := by omega
              rw [if_neg (by omega : ¬(i.val ≤ n - 2)), dif_pos hi_pos,
                  if_pos (by dsimp; omega : (⟨i.val - 1, _⟩ : Fin n).val ≤ n - 2),
                  dif_neg (by omega : ¬(i.val + 1 < n)),
                  if_neg hi0, if_pos hi1, hg0, if_neg (by omega : ¬(i.val + 2 = n))]
              omega
      · rw [if_neg h3]
        have hkn : k = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hcol : ∀ r : Fin n, stepC n (n - 2) r k = if r = ⟨n - 1, by omega⟩ then 1 else 0 := by
          intro r
          simp only [stepC, if_neg hne, if_neg h1, if_neg h2, if_neg h3]
          rw [hkn]
        rw [finSum_congr (fun r => by rw [hcol r])]
        rw [finSum_single_right (fun r => bgzCartan n i r) ⟨n - 1, by omega⟩ 1]
        omega

lemma finSum_mul_ite_prop {n : Nat} (P : Fin n → Prop) [DecidablePred P] (r : Fin n)
    (hP : ∀ i, P i ↔ i = r) (f : Fin n → Int) (c : Int) :
    finSum (fun i => f i * (if P i then c else 0)) = f r * c := by
  rw [finSum_congr (g := fun i => if P i then f i * c else 0)]
  · exact finSum_ite_prop_eq r hP (fun i => f i * c)
  · intro i; split_ifs <;> simp

lemma cartanOfB_stepB_eq (n : Nat) (hn : 3 ≤ n) (j k : Fin n) :
    cartanOfB (stepB n (n - 2)) j k =
      if j = k then 2
      else if (j.val + 1 = k.val ∧ k.val ≤ n - 2) ∨ (k.val + 1 = j.val ∧ j.val ≤ n - 2) ∨
              (j.val + 3 = n ∧ k.val + 1 = n) ∨ (k.val + 3 = n ∧ j.val + 1 = n) then -1
      else 0 := by
  have hj := j.isLt
  have hk := k.isLt
  simp only [cartanOfB]
  by_cases hjk : j = k
  · subst hjk; simp
  · rw [if_neg hjk, if_neg hjk, stepB_final_entry n hn j k]
    have hjkv : j.val ≠ k.val := fun h => hjk (Fin.ext h)
    by_cases h1 : j.val + 1 = k.val ∧ k.val ≤ n - 3
    · have hcond : (j.val + 1 = k.val ∧ k.val ≤ n - 2) ∨ (k.val + 1 = j.val ∧ j.val ≤ n - 2) ∨
          (j.val + 3 = n ∧ k.val + 1 = n) ∨ (k.val + 3 = n ∧ j.val + 1 = n) := Or.inl ⟨h1.1, by omega⟩
      rw [if_pos hcond]
      have hval : (if j.val + 1 = k.val ∧ k.val ≤ n - 3 then (1 : Int) else 0) -
          (if k.val + 1 = j.val ∧ j.val ≤ n - 3 then 1 else 0) +
          ((if j.val + 2 = n ∧ k.val + 3 = n then 1 else 0) -
           (if k.val + 2 = n ∧ j.val + 3 = n then 1 else 0)) +
          ((if j.val + 3 = n ∧ k.val + 1 = n then 1 else 0) -
           (if k.val + 3 = n ∧ j.val + 1 = n then 1 else 0)) = 1 := by split_ifs <;> omega
      rw [hval]; decide
    · by_cases h2 : k.val + 1 = j.val ∧ j.val ≤ n - 3
      · have hcond : (j.val + 1 = k.val ∧ k.val ≤ n - 2) ∨ (k.val + 1 = j.val ∧ j.val ≤ n - 2) ∨
            (j.val + 3 = n ∧ k.val + 1 = n) ∨ (k.val + 3 = n ∧ j.val + 1 = n) := Or.inr (Or.inl ⟨h2.1, by omega⟩)
        rw [if_pos hcond]
        have hval : (if j.val + 1 = k.val ∧ k.val ≤ n - 3 then (1 : Int) else 0) -
            (if k.val + 1 = j.val ∧ j.val ≤ n - 3 then 1 else 0) +
            ((if j.val + 2 = n ∧ k.val + 3 = n then 1 else 0) -
             (if k.val + 2 = n ∧ j.val + 3 = n then 1 else 0)) +
            ((if j.val + 3 = n ∧ k.val + 1 = n then 1 else 0) -
             (if k.val + 3 = n ∧ j.val + 1 = n then 1 else 0)) = -1 := by split_ifs <;> omega
        rw [hval]; decide
      · by_cases h3 : j.val + 2 = n ∧ k.val + 3 = n
        · have hcond : (j.val + 1 = k.val ∧ k.val ≤ n - 2) ∨ (k.val + 1 = j.val ∧ j.val ≤ n - 2) ∨
              (j.val + 3 = n ∧ k.val + 1 = n) ∨ (k.val + 3 = n ∧ j.val + 1 = n) := Or.inr (Or.inl ⟨by omega, by omega⟩)
          rw [if_pos hcond]
          have hval : (if j.val + 1 = k.val ∧ k.val ≤ n - 3 then (1 : Int) else 0) -
              (if k.val + 1 = j.val ∧ j.val ≤ n - 3 then 1 else 0) +
              ((if j.val + 2 = n ∧ k.val + 3 = n then 1 else 0) -
               (if k.val + 2 = n ∧ j.val + 3 = n then 1 else 0)) +
              ((if j.val + 3 = n ∧ k.val + 1 = n then 1 else 0) -
               (if k.val + 3 = n ∧ j.val + 1 = n then 1 else 0)) = 1 := by split_ifs <;> omega
          rw [hval]; decide
        · by_cases h4 : k.val + 2 = n ∧ j.val + 3 = n
          · have hcond : (j.val + 1 = k.val ∧ k.val ≤ n - 2) ∨ (k.val + 1 = j.val ∧ j.val ≤ n - 2) ∨
                (j.val + 3 = n ∧ k.val + 1 = n) ∨ (k.val + 3 = n ∧ j.val + 1 = n) := Or.inl ⟨by omega, by omega⟩
            rw [if_pos hcond]
            have hval : (if j.val + 1 = k.val ∧ k.val ≤ n - 3 then (1 : Int) else 0) -
                (if k.val + 1 = j.val ∧ j.val ≤ n - 3 then 1 else 0) +
                ((if j.val + 2 = n ∧ k.val + 3 = n then 1 else 0) -
                 (if k.val + 2 = n ∧ j.val + 3 = n then 1 else 0)) +
                ((if j.val + 3 = n ∧ k.val + 1 = n then 1 else 0) -
                 (if k.val + 3 = n ∧ j.val + 1 = n then 1 else 0)) = -1 := by split_ifs <;> omega
            rw [hval]; decide
          · by_cases h5 : j.val + 3 = n ∧ k.val + 1 = n
            · have hcond : (j.val + 1 = k.val ∧ k.val ≤ n - 2) ∨ (k.val + 1 = j.val ∧ j.val ≤ n - 2) ∨
                  (j.val + 3 = n ∧ k.val + 1 = n) ∨ (k.val + 3 = n ∧ j.val + 1 = n) := Or.inr (Or.inr (Or.inl h5))
              rw [if_pos hcond]
              have hval : (if j.val + 1 = k.val ∧ k.val ≤ n - 3 then (1 : Int) else 0) -
                  (if k.val + 1 = j.val ∧ j.val ≤ n - 3 then 1 else 0) +
                  ((if j.val + 2 = n ∧ k.val + 3 = n then 1 else 0) -
                   (if k.val + 2 = n ∧ j.val + 3 = n then 1 else 0)) +
                  ((if j.val + 3 = n ∧ k.val + 1 = n then 1 else 0) -
                   (if k.val + 3 = n ∧ j.val + 1 = n then 1 else 0)) = 1 := by split_ifs <;> omega
              rw [hval]; decide
            · by_cases h6 : k.val + 3 = n ∧ j.val + 1 = n
              · have hcond : (j.val + 1 = k.val ∧ k.val ≤ n - 2) ∨ (k.val + 1 = j.val ∧ j.val ≤ n - 2) ∨
                    (j.val + 3 = n ∧ k.val + 1 = n) ∨ (k.val + 3 = n ∧ j.val + 1 = n) := Or.inr (Or.inr (Or.inr h6))
                rw [if_pos hcond]
                have hval : (if j.val + 1 = k.val ∧ k.val ≤ n - 3 then (1 : Int) else 0) -
                    (if k.val + 1 = j.val ∧ j.val ≤ n - 3 then 1 else 0) +
                    ((if j.val + 2 = n ∧ k.val + 3 = n then 1 else 0) -
                     (if k.val + 2 = n ∧ j.val + 3 = n then 1 else 0)) +
                    ((if j.val + 3 = n ∧ k.val + 1 = n then 1 else 0) -
                     (if k.val + 3 = n ∧ j.val + 1 = n then 1 else 0)) = -1 := by split_ifs; all_goals omega
                rw [hval]; decide
              · have hcond : ¬((j.val + 1 = k.val ∧ k.val ≤ n - 2) ∨ (k.val + 1 = j.val ∧ j.val ≤ n - 2) ∨
                    (j.val + 3 = n ∧ k.val + 1 = n) ∨ (k.val + 3 = n ∧ j.val + 1 = n)) := by omega
                rw [if_neg hcond]
                have hval : (if j.val + 1 = k.val ∧ k.val ≤ n - 3 then (1 : Int) else 0) -
                    (if k.val + 1 = j.val ∧ j.val ≤ n - 3 then 1 else 0) +
                    ((if j.val + 2 = n ∧ k.val + 3 = n then 1 else 0) -
                     (if k.val + 2 = n ∧ j.val + 3 = n then 1 else 0)) +
                    ((if j.val + 3 = n ∧ k.val + 1 = n then 1 else 0) -
                     (if k.val + 3 = n ∧ j.val + 1 = n then 1 else 0)) = 0 := by split_ifs; all_goals omega
                rw [hval]; decide

lemma bgzCartan_val (n : Nat) (a b : Fin n) :
    bgzCartan n a b =
      if a.val = b.val then 2
      else if a.val + 1 = b.val ∨ b.val + 1 = a.val then -1
      else if (a.val = 0 ∧ b.val + 1 = n) ∨ (b.val = 0 ∧ a.val + 1 = n) then 1
      else 0 := by
  simp only [bgzCartan, Fin.ext_iff]

lemma stepC_bgz_congr (n : Nat) (hn : 3 ≤ n) :
    matMul (matMul (matTranspose (stepC n (n - 2))) (bgzCartan n)) (stepC n (n - 2)) =
      cartanOfB (stepB n (n - 2)) := by
  have h_pt : ∀ (j p : Fin n),
      finSum (fun i => stepC n (n - 2) i j * bgzCartan n i p) =
        matMul (bgzCartan n) (stepC n (n - 2)) p j := by
    intro j p
    simp only [matMul]
    apply finSum_congr
    intro i
    rw [Int.mul_comm, bgzCartan_symm]
  funext j k
  rw [matMul_assoc, cartanOfB_stepB_eq n hn j k]
  simp only [matMul, matTranspose]
  have hj := j.isLt
  have hk := k.isLt
  have hne : n - 2 ≠ 0 := by omega
  have hw : ∀ i : Fin n,
      (finSum fun k_1 => bgzCartan n i k_1 * stepC n (n - 2) k_1 k) =
        if hk1 : k.val + 1 < n - 2 then bgzCartan n i ⟨k.val + 1, by omega⟩
        else if k.val + 1 = n - 2 then
          (if i.val = 0 then -1 else 0) + (if i.val + 3 = n then -1 else 0) +
          (if i.val + 2 = n then 1 else 0) + (if i.val + 1 = n then -1 else 0)
        else if k.val = n - 2 then
          (if i.val = 0 then 1 else 0) + (if i.val + 2 = n then 1 else 0)
        else bgzCartan n i ⟨n - 1, by omega⟩ :=
    fun i => by simpa only [matMul] using bgz_mul_stepC_col n hn i k
  rw [finSum_congr (fun i => by rw [hw i])]
  by_cases hk1 : k.val + 1 < n - 2
  · simp only [dif_pos hk1]
    rw [h_pt j ⟨k.val + 1, by omega⟩, bgz_mul_stepC_col n hn ⟨k.val + 1, by omega⟩ j]
    by_cases hjk : j = k
    · subst hjk
      simp only [dif_pos hk1, bgzCartan_val]
      simp
    · have hjkv : j.val ≠ k.val := fun h => hjk (Fin.ext h)
      rw [if_neg hjk]
      by_cases hj1 : j.val + 1 < n - 2
      · simp only [dif_pos hj1, bgzCartan_val]
        split_ifs <;> omega
      · by_cases hj2 : j.val + 1 = n - 2
        · simp only [dif_neg hj1, if_pos hj2]
          have c0 : ¬((⟨k.val + 1, by omega⟩ : Fin n).val = 0) := by dsimp; omega
          have c2 : ¬((⟨k.val + 1, by omega⟩ : Fin n).val + 2 = n) := by dsimp; omega
          have c1 : ¬((⟨k.val + 1, by omega⟩ : Fin n).val + 1 = n) := by dsimp; omega
          rw [if_neg c0, if_neg c2, if_neg c1]
          by_cases c3 : (⟨k.val + 1, by omega⟩ : Fin n).val + 3 = n
          · rw [if_pos c3]
            have hcond : (j.val + 1 = k.val ∧ k.val ≤ n - 2) ∨ (k.val + 1 = j.val ∧ j.val ≤ n - 2) ∨
                (j.val + 3 = n ∧ k.val + 1 = n) ∨ (k.val + 3 = n ∧ j.val + 1 = n) := by
              dsimp at c3; exact Or.inr (Or.inl ⟨by omega, by omega⟩)
            rw [if_pos hcond]; omega
          · rw [if_neg c3]
            have hcond : ¬((j.val + 1 = k.val ∧ k.val ≤ n - 2) ∨ (k.val + 1 = j.val ∧ j.val ≤ n - 2) ∨
                (j.val + 3 = n ∧ k.val + 1 = n) ∨ (k.val + 3 = n ∧ j.val + 1 = n)) := by
              dsimp at c3; omega
            rw [if_neg hcond]; omega
        · by_cases hj3 : j.val = n - 2
          · simp only [dif_neg hj1, if_neg hj2, if_pos hj3]
            have c0 : ¬((⟨k.val + 1, by omega⟩ : Fin n).val = 0) := by dsimp; omega
            have c2 : ¬((⟨k.val + 1, by omega⟩ : Fin n).val + 2 = n) := by dsimp; omega
            have hcond : ¬((j.val + 1 = k.val ∧ k.val ≤ n - 2) ∨ (k.val + 1 = j.val ∧ j.val ≤ n - 2) ∨
                (j.val + 3 = n ∧ k.val + 1 = n) ∨ (k.val + 3 = n ∧ j.val + 1 = n)) := by omega
            rw [if_neg c0, if_neg c2, if_neg hcond]; omega
          · simp only [dif_neg hj1, if_neg hj2, if_neg hj3, bgzCartan_val]
            have c1 : ¬((⟨k.val + 1, by omega⟩ : Fin n).val = (⟨n - 1, by omega⟩ : Fin n).val) := by
              dsimp; omega
            have c2 : ¬((⟨k.val + 1, by omega⟩ : Fin n).val + 1 = (⟨n - 1, by omega⟩ : Fin n).val ∨
                (⟨n - 1, by omega⟩ : Fin n).val + 1 = (⟨k.val + 1, by omega⟩ : Fin n).val) := by
              dsimp; omega
            have c3 : ¬(((⟨k.val + 1, by omega⟩ : Fin n).val = 0 ∧ (⟨n - 1, by omega⟩ : Fin n).val + 1 = n) ∨
                ((⟨n - 1, by omega⟩ : Fin n).val = 0 ∧ (⟨k.val + 1, by omega⟩ : Fin n).val + 1 = n)) := by
              dsimp; omega
            have hcond : ¬((j.val + 1 = k.val ∧ k.val ≤ n - 2) ∨ (k.val + 1 = j.val ∧ j.val ≤ n - 2) ∨
                (j.val + 3 = n ∧ k.val + 1 = n) ∨ (k.val + 3 = n ∧ j.val + 1 = n)) := by omega
            rw [if_neg c1, if_neg c2, if_neg c3, if_neg hcond]
  · simp only [dif_neg hk1]
    by_cases hk2 : k.val + 1 = n - 2
    · simp only [if_pos hk2]
      rw [finSum_congr (fun i => by rw [Int.mul_add, Int.mul_add, Int.mul_add])]
      rw [finSum_add, finSum_add, finSum_add]
      have f1 := finSum_mul_ite_prop (fun i : Fin n => i.val = 0) ⟨0, by omega⟩
        (fun i => ⟨fun h => Fin.ext h, fun h => by rw [h]⟩)
        (fun i => stepC n (n - 2) i j) (-1)
      have f2 := finSum_mul_ite_prop (fun i : Fin n => i.val + 3 = n) ⟨n - 3, by omega⟩
        (fun i => ⟨fun h => Fin.ext (by dsimp; omega), fun h => by rw [h]; dsimp; omega⟩)
        (fun i => stepC n (n - 2) i j) (-1)
      have f3 := finSum_mul_ite_prop (fun i : Fin n => i.val + 2 = n) ⟨n - 2, by omega⟩
        (fun i => ⟨fun h => Fin.ext (by dsimp; omega), fun h => by rw [h]; dsimp; omega⟩)
        (fun i => stepC n (n - 2) i j) 1
      have f4 := finSum_mul_ite_prop (fun i : Fin n => i.val + 1 = n) ⟨n - 1, by omega⟩
        (fun i => ⟨fun h => Fin.ext (by dsimp; omega), fun h => by rw [h]; dsimp; omega⟩)
        (fun i => stepC n (n - 2) i j) (-1)
      rw [f1, f2, f3, f4]
      by_cases hjk : j = k
      · subst hjk
        have hs : ∀ i : Fin n, stepC n (n - 2) i j = if i.val < n - 2 then -1 else 0 :=
          fun i => by simp only [stepC, if_neg hne, if_neg hk1, if_pos hk2]
        rw [hs, hs, hs, hs, if_pos rfl]
        rw [if_pos (by dsimp; omega), if_pos (by dsimp; omega),
            if_neg (by dsimp; omega), if_neg (by dsimp; omega)]
        decide
      · have hjkv : j.val ≠ k.val := fun h => hjk (Fin.ext h)
        rw [if_neg hjk]
        by_cases hj1 : j.val + 1 < n - 2
        · simp only [stepC, if_neg hne, if_pos hj1]
          have s1 : (if (⟨0, by omega⟩ : Fin n).val = j.val + 1 then (1 : Int) else 0) = 0 := if_neg (by dsimp; omega)
          have s3 : (if (⟨n - 2, by omega⟩ : Fin n).val = j.val + 1 then (1 : Int) else 0) = 0 := if_neg (by dsimp; omega)
          have s4 : (if (⟨n - 1, by omega⟩ : Fin n).val = j.val + 1 then (1 : Int) else 0) = 0 := if_neg (by dsimp; omega)
          rw [s1, s3, s4]
          by_cases hjn3 : (⟨n - 3, by omega⟩ : Fin n).val = j.val + 1
          · rw [if_pos hjn3]
            have hcond : (j.val + 1 = k.val ∧ k.val ≤ n - 2) ∨ (k.val + 1 = j.val ∧ j.val ≤ n - 2) ∨
                (j.val + 3 = n ∧ k.val + 1 = n) ∨ (k.val + 3 = n ∧ j.val + 1 = n) := by
              dsimp at hjn3; exact Or.inl ⟨by omega, by omega⟩
            rw [if_pos hcond]; omega
          · rw [if_neg hjn3]
            have hcond : ¬((j.val + 1 = k.val ∧ k.val ≤ n - 2) ∨ (k.val + 1 = j.val ∧ j.val ≤ n - 2) ∨
                (j.val + 3 = n ∧ k.val + 1 = n) ∨ (k.val + 3 = n ∧ j.val + 1 = n)) := by
              dsimp at hjn3; omega
            rw [if_neg hcond]; omega
        · by_cases hj2 : j.val + 1 = n - 2
          · exfalso; exact hjkv (by omega)
          · by_cases hj3 : j.val = n - 2
            · simp only [stepC, if_neg hne, if_neg hj1, if_neg hj2, if_pos hj3]
              have s1 : (if (⟨0, by omega⟩ : Fin n).val ≤ n - 2 then (1 : Int) else 0) = 1 := if_pos (by dsimp; omega)
              have s2 : (if (⟨n - 3, by omega⟩ : Fin n).val ≤ n - 2 then (1 : Int) else 0) = 1 := if_pos (by dsimp; omega)
              have s3 : (if (⟨n - 2, by omega⟩ : Fin n).val ≤ n - 2 then (1 : Int) else 0) = 1 := if_pos (by dsimp; omega)
              have s4 : (if (⟨n - 1, by omega⟩ : Fin n).val ≤ n - 2 then (1 : Int) else 0) = 0 := if_neg (by dsimp; omega)
              have hcond : (j.val + 1 = k.val ∧ k.val ≤ n - 2) ∨ (k.val + 1 = j.val ∧ j.val ≤ n - 2) ∨
                  (j.val + 3 = n ∧ k.val + 1 = n) ∨ (k.val + 3 = n ∧ j.val + 1 = n) :=
                Or.inr (Or.inl ⟨by omega, by omega⟩)
              rw [s1, s2, s3, s4, if_pos hcond]; omega
            · simp only [stepC, if_neg hne, if_neg hj1, if_neg hj2, if_neg hj3, Fin.ext_iff]
              have s1 : (if (⟨0, by omega⟩ : Fin n).val = j.val then (1 : Int) else 0) = 0 := if_neg (by dsimp; omega)
              have s2 : (if (⟨n - 3, by omega⟩ : Fin n).val = j.val then (1 : Int) else 0) = 0 := if_neg (by dsimp; omega)
              have s3 : (if (⟨n - 2, by omega⟩ : Fin n).val = j.val then (1 : Int) else 0) = 0 := if_neg (by dsimp; omega)
              have s4 : (if (⟨n - 1, by omega⟩ : Fin n).val = j.val then (1 : Int) else 0) = 1 := if_pos (by dsimp; omega)
              have hcond : (j.val + 1 = k.val ∧ k.val ≤ n - 2) ∨ (k.val + 1 = j.val ∧ j.val ≤ n - 2) ∨
                  (j.val + 3 = n ∧ k.val + 1 = n) ∨ (k.val + 3 = n ∧ j.val + 1 = n) :=
                Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
              rw [s1, s2, s3, s4, if_pos hcond]; omega
    · simp only [if_neg hk2]
      by_cases hk3 : k.val = n - 2
      · simp only [if_pos hk3]
        rw [finSum_congr (fun i => by rw [Int.mul_add])]
        rw [finSum_add]
        have f1 := finSum_mul_ite_prop (fun i : Fin n => i.val = 0) ⟨0, by omega⟩
          (fun i => ⟨fun h => Fin.ext h, fun h => by rw [h]⟩)
          (fun i => stepC n (n - 2) i j) 1
        have f2 := finSum_mul_ite_prop (fun i : Fin n => i.val + 2 = n) ⟨n - 2, by omega⟩
          (fun i => ⟨fun h => Fin.ext (by dsimp; omega), fun h => by rw [h]; dsimp; omega⟩)
          (fun i => stepC n (n - 2) i j) 1
        rw [f1, f2]
        by_cases hjk : j = k
        · subst hjk
          have hs : ∀ i : Fin n, stepC n (n - 2) i j = if i.val ≤ n - 2 then 1 else 0 :=
            fun i => by simp only [stepC, if_neg hne, if_neg hk1, if_neg hk2, if_pos hk3]
          rw [hs, hs, if_pos rfl]
          rw [if_pos (by dsimp; omega), if_pos (by dsimp; omega)]
          decide
        · have hjkv : j.val ≠ k.val := fun h => hjk (Fin.ext h)
          rw [if_neg hjk]
          by_cases hj1 : j.val + 1 < n - 2
          · simp only [stepC, if_neg hne, if_pos hj1]
            have s1 : (if (⟨0, by omega⟩ : Fin n).val = j.val + 1 then (1 : Int) else 0) = 0 := if_neg (by dsimp; omega)
            have s2 : (if (⟨n - 2, by omega⟩ : Fin n).val = j.val + 1 then (1 : Int) else 0) = 0 := if_neg (by dsimp; omega)
            have hcond : ¬((j.val + 1 = k.val ∧ k.val ≤ n - 2) ∨ (k.val + 1 = j.val ∧ j.val ≤ n - 2) ∨
                (j.val + 3 = n ∧ k.val + 1 = n) ∨ (k.val + 3 = n ∧ j.val + 1 = n)) := by omega
            rw [s1, s2, if_neg hcond]; omega
          · by_cases hj2 : j.val + 1 = n - 2
            · simp only [stepC, if_neg hne, if_neg hj1, if_pos hj2]
              have s1 : (if (⟨0, by omega⟩ : Fin n).val < n - 2 then (-1 : Int) else 0) = -1 := if_pos (by dsimp; omega)
              have s2 : (if (⟨n - 2, by omega⟩ : Fin n).val < n - 2 then (-1 : Int) else 0) = 0 := if_neg (by dsimp; omega)
              have hcond : (j.val + 1 = k.val ∧ k.val ≤ n - 2) ∨ (k.val + 1 = j.val ∧ j.val ≤ n - 2) ∨
                  (j.val + 3 = n ∧ k.val + 1 = n) ∨ (k.val + 3 = n ∧ j.val + 1 = n) :=
                Or.inl ⟨by omega, by omega⟩
              rw [s1, s2, if_pos hcond]; omega
            · by_cases hj3 : j.val = n - 2
              · exfalso; exact hjkv (by omega)
              · simp only [stepC, if_neg hne, if_neg hj1, if_neg hj2, if_neg hj3, Fin.ext_iff]
                have s1 : (if (⟨0, by omega⟩ : Fin n).val = j.val then (1 : Int) else 0) = 0 := if_neg (by dsimp; omega)
                have s2 : (if (⟨n - 2, by omega⟩ : Fin n).val = j.val then (1 : Int) else 0) = 0 := if_neg (by dsimp; omega)
                have hcond : ¬((j.val + 1 = k.val ∧ k.val ≤ n - 2) ∨ (k.val + 1 = j.val ∧ j.val ≤ n - 2) ∨
                    (j.val + 3 = n ∧ k.val + 1 = n) ∨ (k.val + 3 = n ∧ j.val + 1 = n)) := by omega
                rw [s1, s2, if_neg hcond]; omega
      · simp only [if_neg hk3]
        rw [h_pt j ⟨n - 1, by omega⟩, bgz_mul_stepC_col n hn ⟨n - 1, by omega⟩ j]
        by_cases hjk : j = k
        · subst hjk
          simp only [dif_neg hk1, if_neg hk2, if_neg hk3, bgzCartan_val]
          simp
        · have hjkv : j.val ≠ k.val := fun h => hjk (Fin.ext h)
          rw [if_neg hjk]
          by_cases hj1 : j.val + 1 < n - 2
          · simp only [dif_pos hj1, bgzCartan_val]
            have c1 : ¬((⟨n - 1, by omega⟩ : Fin n).val = (⟨j.val + 1, by omega⟩ : Fin n).val) := by dsimp; omega
            have c2 : ¬((⟨n - 1, by omega⟩ : Fin n).val + 1 = (⟨j.val + 1, by omega⟩ : Fin n).val ∨
                (⟨j.val + 1, by omega⟩ : Fin n).val + 1 = (⟨n - 1, by omega⟩ : Fin n).val) := by dsimp; omega
            have c3 : ¬(((⟨n - 1, by omega⟩ : Fin n).val = 0 ∧ (⟨j.val + 1, by omega⟩ : Fin n).val + 1 = n) ∨
                ((⟨j.val + 1, by omega⟩ : Fin n).val = 0 ∧ (⟨n - 1, by omega⟩ : Fin n).val + 1 = n)) := by dsimp; omega
            have hcond : ¬((j.val + 1 = k.val ∧ k.val ≤ n - 2) ∨ (k.val + 1 = j.val ∧ j.val ≤ n - 2) ∨
                (j.val + 3 = n ∧ k.val + 1 = n) ∨ (k.val + 3 = n ∧ j.val + 1 = n)) := by omega
            rw [if_neg c1, if_neg c2, if_neg c3, if_neg hcond]
          · by_cases hj2 : j.val + 1 = n - 2
            · simp only [dif_neg hj1, if_pos hj2]
              have c0 : ¬((⟨n - 1, by omega⟩ : Fin n).val = 0) := by dsimp; omega
              have c3 : ¬((⟨n - 1, by omega⟩ : Fin n).val + 3 = n) := by dsimp; omega
              have c2 : ¬((⟨n - 1, by omega⟩ : Fin n).val + 2 = n) := by dsimp; omega
              have c1 : (⟨n - 1, by omega⟩ : Fin n).val + 1 = n := by dsimp; omega
              have hcond : (j.val + 1 = k.val ∧ k.val ≤ n - 2) ∨ (k.val + 1 = j.val ∧ j.val ≤ n - 2) ∨
                  (j.val + 3 = n ∧ k.val + 1 = n) ∨ (k.val + 3 = n ∧ j.val + 1 = n) :=
                Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
              rw [if_neg c0, if_neg c3, if_neg c2, if_pos c1, if_pos hcond]; omega
            · by_cases hj3 : j.val = n - 2
              · simp only [dif_neg hj1, if_neg hj2, if_pos hj3]
                have c0 : ¬((⟨n - 1, by omega⟩ : Fin n).val = 0) := by dsimp; omega
                have c2 : ¬((⟨n - 1, by omega⟩ : Fin n).val + 2 = n) := by dsimp; omega
                have hcond : ¬((j.val + 1 = k.val ∧ k.val ≤ n - 2) ∨ (k.val + 1 = j.val ∧ j.val ≤ n - 2) ∨
                    (j.val + 3 = n ∧ k.val + 1 = n) ∨ (k.val + 3 = n ∧ j.val + 1 = n)) := by omega
                rw [if_neg c0, if_neg c2, if_neg hcond]; omega
              · exfalso; exact hjkv (by omega)

-- Section 4: Cyclic shift equivariance and arc realization (Part 3)

def rot (n : Nat) (hn : 0 < n) (a i : Fin n) : Fin n :=
  ⟨(i.val + a.val) % n, Nat.mod_lt _ hn⟩

def unrot (n : Nat) (hn : 0 < n) (a i : Fin n) : Fin n :=
  ⟨(i.val + n - a.val) % n, Nat.mod_lt _ hn⟩

lemma rot_unrot (n : Nat) (hn : 0 < n) (a i : Fin n) :
    rot n hn a (unrot n hn a i) = i := by
  apply Fin.ext
  have hi := i.isLt
  have ha := a.isLt
  simp only [rot, unrot]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h1 : i.val + n - a.val + a.val = i.val + n := by omega
  rw [h1, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt hi

lemma unrot_rot (n : Nat) (hn : 0 < n) (a i : Fin n) :
    unrot n hn a (rot n hn a i) = i := by
  apply Fin.ext
  have hi := i.isLt
  have ha := a.isLt
  simp only [rot, unrot]
  have hsub : (i.val + a.val) % n + n - a.val = (i.val + a.val) % n + (n - a.val) := by omega
  rw [hsub, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h1 : i.val + a.val + (n - a.val) = i.val + n := by omega
  rw [h1, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt hi

def liftMat {n : Nat} (σ : Fin n → Fin n) (M : Fin n → Fin n → Int) :
    Fin n → Fin n → Int :=
  fun i j => M (σ i) (σ j)

lemma mod_add_sub_cancel_eq (n a x y : Nat) (ha : a < n) (hy : y < n) :
    (x + (n - a)) % n = (y + (n - a)) % n ↔ x % n = y := by
  constructor
  · intro h
    have h' : ((x + (n - a)) % n + a) % n = ((y + (n - a)) % n + a) % n := by rw [h]
    have hl : ((x + (n - a)) % n + a) % n = x % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : x + (n - a) + a = x + n := by omega
      rw [this, Nat.add_mod_right]
    have hr : ((y + (n - a)) % n + a) % n = y := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : y + (n - a) + a = y + n := by omega
      rw [this, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt hy
    rw [← hl, ← hr, h']
  · intro h
    have hl : (x + (n - a)) % n = (x % n + (n - a)) % n := by
      rw [Nat.add_mod x (n - a) n]
      symm
      rw [Nat.add_mod (x % n) (n - a) n, Nat.mod_mod]
    rw [hl, h]

lemma liftMat_cycleB (n : Nat) (hn : 0 < n) (a : Fin n) :
    liftMat (unrot n hn a) (cycleB n) = cycleB n := by
  have heq : ∀ x y : Fin n, ((unrot n hn a x).val + 1) % n = (unrot n hn a y).val ↔
      (x.val + 1) % n = y.val := by
    intro x y
    have hx := x.isLt
    have hy := y.isLt
    have ha := a.isLt
    simp only [unrot]
    have h1 : ((x.val + n - a.val) % n + 1) % n = (x.val + 1 + (n - a.val)) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1
      omega
    have h2 : (y.val + n - a.val) % n = (y.val + (n - a.val)) % n := by
      congr 1
      omega
    rw [h1, h2]
    exact mod_add_sub_cancel_eq n a.val (x.val + 1) y.val ha hy
  funext i j
  simp only [liftMat, cycleB, heq i j, heq j i]

lemma liftMat_idMat (n : Nat) (hn : 0 < n) (a : Fin n) :
    liftMat (unrot n hn a) (idMat n) = idMat n := by
  funext i j
  simp only [liftMat, idMat]
  have heq : unrot n hn a i = unrot n hn a j ↔ i = j := by
    constructor
    · intro h
      have := congrArg (rot n hn a) h
      simpa [rot_unrot] using this
    · intro h
      rw [h]
  simp [heq]

lemma mutateB_liftMat {n : Nat} (σ σinv : Fin n → Fin n)
    (h1 : ∀ i, σ (σinv i) = i) (h2 : ∀ i, σinv (σ i) = i)
    (B : Fin n → Fin n → Int) (k : Fin n) :
    mutateB (liftMat σ B) (σinv k) = liftMat σ (mutateB B k) := by
  funext i j
  simp only [mutateB, liftMat, h1]
  have heq : ∀ x : Fin n, x = σinv k ↔ σ x = k := by
    intro x
    constructor
    · intro h; rw [h, h1]
    · intro h; rw [← h, h2]
  simp [heq i, heq j]

lemma mutateC_liftMat {n : Nat} (σ σinv : Fin n → Fin n)
    (h1 : ∀ i, σ (σinv i) = i) (h2 : ∀ i, σinv (σ i) = i)
    (B C : Fin n → Fin n → Int) (k : Fin n) :
    mutateC (liftMat σ B) (liftMat σ C) (σinv k) = liftMat σ (mutateC B C k) := by
  funext i j
  simp only [mutateC, liftMat, h1]
  have heq : j = σinv k ↔ σ j = k := by
    constructor
    · intro h; rw [h, h1]
    · intro h; rw [← h, h2]
  simp [heq]

lemma isSignCoherentCol_liftMat {n : Nat} (σ σinv : Fin n → Fin n)
    (h1 : ∀ i, σ (σinv i) = i)
    (C : Fin n → Fin n → Int) (k : Fin n) :
    IsSignCoherentCol (liftMat σ C) (σinv k) ↔ IsSignCoherentCol C k := by
  simp only [IsSignCoherentCol, liftMat, h1]
  constructor
  · intro h
    rcases h with hpos | hneg
    · left; intro i; have := hpos (σinv i); rw [h1] at this; exact this
    · right; intro i; have := hneg (σinv i); rw [h1] at this; exact this
  · intro h
    rcases h with hpos | hneg
    · left; intro i; exact hpos (σ i)
    · right; intro i; exact hneg (σ i)

lemma mutateSeq_liftMat {n : Nat} (σ σinv : Fin n → Fin n)
    (h1 : ∀ i, σ (σinv i) = i) (h2 : ∀ i, σinv (σ i) = i)
    (ks : List (Fin n)) (B C : Fin n → Fin n → Int) :
    mutateSeq (liftMat σ B) (liftMat σ C) (ks.map σinv) =
      (liftMat σ (mutateSeq B C ks).1, liftMat σ (mutateSeq B C ks).2) := by
  induction ks generalizing B C with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons, mutateSeq]
    rw [mutateB_liftMat σ σinv h1 h2, mutateC_liftMat σ σinv h1 h2]
    exact ih (mutateB B k) (mutateC B C k)

lemma isSignCoherentSeq_liftMat {n : Nat} (σ σinv : Fin n → Fin n)
    (h1 : ∀ i, σ (σinv i) = i) (h2 : ∀ i, σinv (σ i) = i)
    (ks : List (Fin n)) (B C : Fin n → Fin n → Int) :
    IsSignCoherentSeq (liftMat σ B) (liftMat σ C) (ks.map σinv) ↔
      IsSignCoherentSeq B C ks := by
  induction ks generalizing B C with
  | nil => simp [IsSignCoherentSeq]
  | cons k ks ih =>
    simp only [List.map_cons, IsSignCoherentSeq]
    rw [isSignCoherentCol_liftMat σ σinv h1, mutateB_liftMat σ σinv h1 h2, mutateC_liftMat σ σinv h1 h2]
    rw [ih (mutateB B k) (mutateC B C k)]

lemma stepC_col_arc0 (n l : Nat) (hl1 : 1 ≤ l) (hln : l < n) (i : Fin n) :
    stepC n (l - 1) i ⟨l - 1, by omega⟩ = if i.val < l then 1 else 0 := by
  simp only [stepC]
  by_cases h0 : l - 1 = 0
  · rw [if_pos h0]
    have hl_eq : l = 1 := by omega
    subst hl_eq
    by_cases hi0 : i = ⟨0, by omega⟩
    · subst hi0; simp
    · have hival : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
      have hnot : ¬(i.val < 1) := by omega
      simp [hi0, hnot]
  · rw [if_neg h0]
    split_ifs <;> omega

-- Section 5: Quadratic form characterization (Part 4)

lemma finSum_nonneg {n : Nat} (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSum f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    simp only [finSum]
    have h1 := ih (fun i => f i.castSucc) (fun i => h i.castSucc)
    have h2 := h ⟨m, Nat.lt_succ_self m⟩
    omega

lemma finSum_eq_zero_of_nonneg {n : Nat} (f : Fin n → Int) (h : ∀ i, 0 ≤ f i)
    (hsum : finSum f = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ m ih =>
    simp only [finSum] at hsum
    have h1 := finSum_nonneg (fun i : Fin m => f i.castSucc) (fun i => h i.castSucc)
    have h2 := h ⟨m, Nat.lt_succ_self m⟩
    have hz1 : finSum (fun i : Fin m => f i.castSucc) = 0 := by omega
    have hz2 : f ⟨m, Nat.lt_succ_self m⟩ = 0 := by omega
    intro i
    by_cases him : i.val = m
    · have hieq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him
      rw [hieq, hz2]
    · have hilt : i.val < m := by have := i.isLt; omega
      have hieq : i = Fin.castSucc ⟨i.val, hilt⟩ := Fin.ext rfl
      rw [hieq]
      exact ih (fun j => f j.castSucc) (fun j => h j.castSucc) hz1 ⟨i.val, hilt⟩

lemma finSum_eq_one_of_nonneg {n : Nat} (f : Fin n → Int) (h : ∀ i, 0 ≤ f i)
    (hsum : finSum f = 1) : ∃ b : Fin n, f b = 1 ∧ ∀ i : Fin n, i ≠ b → f i = 0 := by
  induction n with
  | zero =>
    simp only [finSum] at hsum
    omega
  | succ m ih =>
    simp only [finSum] at hsum
    have h1 := finSum_nonneg (fun i : Fin m => f i.castSucc) (fun i => h i.castSucc)
    have h2 := h ⟨m, Nat.lt_succ_self m⟩
    by_cases hlast : f ⟨m, Nat.lt_succ_self m⟩ = 1
    · have hz : finSum (fun i : Fin m => f i.castSucc) = 0 := by omega
      have hall := finSum_eq_zero_of_nonneg (fun i : Fin m => f i.castSucc) (fun i => h i.castSucc) hz
      refine ⟨⟨m, Nat.lt_succ_self m⟩, hlast, ?_⟩
      intro i hne
      have hilt : i.val < m := by
        have := i.isLt
        have : i.val ≠ m := fun heq => hne (Fin.ext heq)
        omega
      have hieq : i = Fin.castSucc ⟨i.val, hilt⟩ := Fin.ext rfl
      rw [hieq]
      exact hall ⟨i.val, hilt⟩
    · have hsum' : finSum (fun i : Fin m => f i.castSucc) = 1 := by omega
      have hlast0 : f ⟨m, Nat.lt_succ_self m⟩ = 0 := by omega
      obtain ⟨b, hb1, hb_rest⟩ := ih (fun i => f i.castSucc) (fun i => h i.castSucc) hsum'
      refine ⟨b.castSucc, hb1, ?_⟩
      intro i hne
      by_cases him : i.val = m
      · have hieq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him
        rw [hieq, hlast0]
      · have hilt : i.val < m := by have := i.isLt; omega
        have hieq : i = Fin.castSucc ⟨i.val, hilt⟩ := Fin.ext rfl
        rw [hieq]
        apply hb_rest ⟨i.val, hilt⟩
        intro heq
        apply hne
        rw [hieq, heq]

lemma cycleQuadForm_neg {n : Nat} (hn : 0 < n) (v : Fin n → Int) :
    cycleQuadForm hn (fun i => -v i) = cycleQuadForm hn v := by
  simp only [cycleQuadForm]
  apply finSum_congr
  intro i
  grind

lemma cycleQuadForm_ones {n : Nat} (hn : 0 < n) :
    cycleQuadForm hn (fun _ => 1) = 0 := by
  simp only [cycleQuadForm]
  rw [finSum_congr (g := fun _ => 0)]
  · exact finSum_zero n
  · intro i; omega

lemma mod_sub_add_cancel {n : Nat} (x a : Nat) (hx : x < n) (ha : a < n) :
    (a + (x + n - a) % n) % n = x := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h1 : a + (x + n - a) = x + n := by omega
  rw [h1, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt hx

lemma mod_add_sub_eq {n : Nat} (x y a : Nat) (hx : x < n) (hy : y < n) (ha : a < n) :
    (x + n - a) % n = y ↔ x = (a + y) % n := by
  constructor
  · intro h
    rw [← h, mod_sub_add_cancel x a hx ha]
  · intro h
    rw [h]
    have hsub : (a + y) % n + n - a = (a + y) % n + (n - a) := by omega
    rw [hsub, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 : a + y + (n - a) = y + n := by omega
    rw [h1, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt hy

lemma cycleQuadForm_arc {n : Nat} (hn : 0 < n) (a : Fin n) (l : Nat)
    (hl1 : 1 ≤ l) (hln : l < n) :
    cycleQuadForm hn (cyclicArcVec n a l) = 1 := by
  simp only [cycleQuadForm, cyclicArcVec]
  have ha := a.isLt
  let b : Fin n := ⟨(a.val + l - 1) % n, Nat.mod_lt _ hn⟩
  rw [finSum_congr (g := fun i => if i = b then (1 : Int) else 0)]
  · exact finSum_ite_eq b (fun _ => 1)
  · intro i
    have hi := i.isLt
    have hstep : ((i.val + 1) % n + n - a.val) % n = ((i.val + n - a.val) % n + 1) % n := by
      have h1 : (i.val + 1) % n + n - a.val = (i.val + 1) % n + (n - a.val) := by omega
      have h2 : i.val + n - a.val = i.val + (n - a.val) := by omega
      rw [h1, h2, Nat.add_mod ((i.val + 1) % n), Nat.mod_mod, ← Nat.add_mod]
      symm
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h3 : i.val + (n - a.val) + 1 = i.val + 1 + (n - a.val) := by omega
      rw [h3]
    rw [hstep]
    have hri : (i.val + n - a.val) % n < n := Nat.mod_lt _ hn
    have hbeqv : i = b ↔ (i.val + n - a.val) % n = l - 1 := by
      rw [Fin.ext_iff]
      dsimp [b]
      have hsub : a.val + l - 1 = a.val + (l - 1) := by omega
      rw [hsub]
      exact (mod_add_sub_eq i.val (l - 1) a.val hi (by omega) ha).symm
    by_cases hib : i = b
    · rw [if_pos hib]
      have hri_eq : (i.val + n - a.val) % n = l - 1 := hbeqv.mp hib
      rw [hri_eq]
      have hlt : l - 1 < l := by omega
      have hmod : (l - 1 + 1) % n = l := by
        rw [show l - 1 + 1 = l by omega]
        exact Nat.mod_eq_of_lt hln
      rw [if_pos hlt, hmod, if_neg (Nat.lt_irrefl l)]
      omega
    · rw [if_neg hib]
      have hri_ne : (i.val + n - a.val) % n ≠ l - 1 := fun h => hib (hbeqv.mpr h)
      by_cases hlt : (i.val + n - a.val) % n < l
      · have hmod : ((i.val + n - a.val) % n + 1) % n = (i.val + n - a.val) % n + 1 :=
          Nat.mod_eq_of_lt (by omega)
        have hlt2 : ((i.val + n - a.val) % n + 1) % n < l := by omega
        rw [if_pos hlt, if_pos hlt2]
        omega
      · rw [if_neg hlt]
        split_ifs <;> omega

lemma cycleQuadForm_eq_one_imp_arc {n : Nat} (hn : 0 < n) (v : Fin n → Int)
    (hv01 : ∀ i, v i = 0 ∨ v i = 1) (hq : cycleQuadForm hn v = 1) :
    ∃ (a : Fin n) (l : Nat), 1 ≤ l ∧ l < n ∧ v = cyclicArcVec n a l := by
  let term : Fin n → Int := fun i => v i * v i - v i * v ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩
  have hnonneg : ∀ i, 0 ≤ term i := by
    intro i
    dsimp [term]
    rcases hv01 i with h | h <;> rcases hv01 ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ with h' | h' <;>
      rw [h, h'] <;> omega
  obtain ⟨b, hb1, hb_rest⟩ := finSum_eq_one_of_nonneg term hnonneg hq
  have hb_vals : v b = 1 ∧ v ⟨(b.val + 1) % n, Nat.mod_lt _ hn⟩ = 0 := by
    dsimp [term] at hb1
    rcases hv01 b with h | h <;> rcases hv01 ⟨(b.val + 1) % n, Nat.mod_lt _ hn⟩ with h' | h' <;>
      rw [h, h'] at hb1
    · omega
    · omega
    · exact ⟨h, h'⟩
    · omega
  let nextK : Nat → Fin n := fun k => ⟨(b.val + 1 + k) % n, Nat.mod_lt _ hn⟩
  have hnext0 : v (nextK 0) = 0 := by
    dsimp [nextK]
    have h0 : b.val + 1 + 0 = b.val + 1 := by omega
    have heq : (⟨(b.val + 1 + 0) % n, Nat.mod_lt _ hn⟩ : Fin n) =
        ⟨(b.val + 1) % n, Nat.mod_lt _ hn⟩ := Fin.ext (by rw [h0])
    rw [heq]
    exact hb_vals.2
  have hnextLast : v (nextK (n - 1)) = 1 := by
    have heq : nextK (n - 1) = b := by
      apply Fin.ext
      dsimp [nextK]
      have h1 : b.val + 1 + (n - 1) = b.val + n := by omega
      rw [h1, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt b.isLt
    rw [heq]
    exact hb_vals.1
  have hfind : ∀ k : Nat, k ≤ n - 1 → (∃ j ≤ k, v (nextK j) = 1) →
      ∃ m : Nat, m ≤ k ∧ 1 ≤ m ∧ v (nextK m) = 1 ∧ ∀ r < m, v (nextK r) = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ hex
      obtain ⟨j, hj0, hj1⟩ := hex
      have : j = 0 := by omega
      subst this
      rw [hnext0] at hj1
      omega
    | succ k ih =>
      intro hkn hex
      by_cases hprev : ∃ j ≤ k, v (nextK j) = 1
      · obtain ⟨m, hmk, hm1, hvm, hzero⟩ := ih (by omega) hprev
        exact ⟨m, by omega, hm1, hvm, hzero⟩
      · obtain ⟨j, hjk, hj1⟩ := hex
        have hj_eq : j = k + 1 := by
          by_contra hne
          exact hprev ⟨j, by omega, hj1⟩
        subst hj_eq
        refine ⟨k + 1, le_refl _, by omega, hj1, ?_⟩
        intro r hr
        rcases hv01 (nextK r) with h0 | h1
        · exact h0
        · exfalso; exact hprev ⟨r, by omega, h1⟩
  obtain ⟨m, hmn1, hm1, hvm, hmzero⟩ := hfind (n - 1) (le_refl _) ⟨n - 1, le_refl _, hnextLast⟩
  have hstay : ∀ d : Nat, m + d < n → v (nextK (m + d)) = 1 := by
    intro d
    induction d with
    | zero =>
      intro _
      exact hvm
    | succ d ih =>
      intro hmd
      have hprev := ih (by omega)
      have hne_b : nextK (m + d) ≠ b := by
        intro heq
        have hval := congrArg Fin.val heq
        dsimp [nextK] at hval
        have hadd : ((b.val + 1 + (m + d)) % n + (n - b.val)) % n = (b.val + (n - b.val)) % n := by
          rw [hval]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hadd
        have hb_lt := b.isLt
        have hlhs : b.val + 1 + (m + d) + (n - b.val) = (m + d + 1) + n := by omega
        have hrhs : b.val + (n - b.val) = n := by omega
        rw [hlhs, hrhs, Nat.add_mod_right, Nat.mod_self] at hadd
        rw [Nat.mod_eq_of_lt (by omega)] at hadd
        omega
      have hterm0 := hb_rest (nextK (m + d)) hne_b
      dsimp [term] at hterm0
      rw [hprev] at hterm0
      have hsucc_eq : (⟨((nextK (m + d)).val + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) =
          nextK (m + (d + 1)) := by
        apply Fin.ext
        dsimp [nextK]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1
      rw [hsucc_eq] at hterm0
      rcases hv01 (nextK (m + (d + 1))) with h0 | h1
      · rw [h0] at hterm0; omega
      · exact h1
  let a : Fin n := nextK m
  let l : Nat := n - m
  refine ⟨a, l, by omega, by omega, ?_⟩
  funext i
  have hi := i.isLt
  have ha := a.isLt
  simp only [cyclicArcVec]
  let r : Nat := (i.val + n - a.val) % n
  have hr_lt : r < n := Nat.mod_lt _ hn
  have hmod_i : i.val = (b.val + 1 + m + r) % n := by
    have h1 : i.val = (a.val + r) % n := (mod_sub_add_cancel i.val a.val hi ha).symm
    rw [h1]
    dsimp [a, nextK]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  by_cases hrl : r < l
  · rw [if_pos hrl]
    have hieq : i = nextK (m + r) := by
      apply Fin.ext
      dsimp [nextK]
      rw [hmod_i]
      congr 1
      omega
    rw [hieq]
    exact hstay r (by omega)
  · rw [if_neg hrl]
    have hieq : i = nextK (m + r - n) := by
      apply Fin.ext
      dsimp [nextK]
      rw [hmod_i]
      have h1 : b.val + 1 + m + r = b.val + 1 + (m + r - n) + n := by omega
      rw [h1, Nat.add_mod_right]
    rw [hieq]
    exact hmzero (m + r - n) (by omega)

end OMA.P_mo_241592

open OMA.P_mo_241592 in
theorem OMA.solution : type_of% @OMA.S_mo_241592.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1
    intro n B₀ hskew₀
    refine ⟨?_, ?_, ?_⟩
    · intro C k
      exact ⟨mutateB_skew B₀ hskew₀ k, mutateB_invol B₀ k, mutateC_invol B₀ C k⟩
    · intro ks hsc
      have hdual0 : matMul (matMul (matTranspose (idMat n)) B₀) (idMat n) = B₀ := by
        rw [matTranspose_id, matMul_id_left, matMul_id_right]
      -- Wait: check matTranspose_id is present!
      obtain ⟨hdual, G, hCG, hGC⟩ := mutateSeq_inv B₀ hskew₀ ks B₀ (idMat n) (idMat n)
        hskew₀ hdual0 (matMul_id_left (idMat n)) (matMul_id_left (idMat n)) hsc
      refine ⟨hdual, ⟨G, hCG, hGC⟩, ?_⟩
      intro j d hd
      have h1 : finSum (fun i => G j i * (mutateSeq B₀ (idMat n) ks).2 i j) = 1 := by
        have := congrFun (congrFun hGC j) j
        simpa [matMul, idMat] using this
      rw [← h1]
      refine finSum_dvd d _ (fun i => ?_)
      rcases hd i with ⟨q, hq⟩
      exact ⟨G j i * q, by rw [hq, Int.mul_left_comm]⟩
    · intro ks₁ ks₂ hsc₁ hsc₂
      have hdual0 : matMul (matMul (matTranspose (idMat n)) B₀) (idMat n) = B₀ := by
        rw [matTranspose_id, matMul_id_left, matMul_id_right]
      obtain ⟨hdual₁, G₁, hCG₁, hGC₁⟩ := mutateSeq_inv B₀ hskew₀ ks₁ B₀ (idMat n) (idMat n)
        hskew₀ hdual0 (matMul_id_left (idMat n)) (matMul_id_left (idMat n)) hsc₁
      obtain ⟨hdual₂, G₂, hCG₂, hGC₂⟩ := mutateSeq_inv B₀ hskew₀ ks₂ B₀ (idMat n) (idMat n)
        hskew₀ hdual0 (matMul_id_left (idMat n)) (matMul_id_left (idMat n)) hsc₂
      let r₁ := mutateSeq B₀ (idMat n) ks₁
      let r₂ := mutateSeq B₀ (idMat n) ks₂
      refine ⟨matMul G₁ r₂.2, matMul G₂ r₁.2, ?_, ?_, ?_, ?_⟩
      · calc matMul (matMul G₁ r₂.2) (matMul G₂ r₁.2)
            = matMul G₁ (matMul r₂.2 (matMul G₂ r₁.2)) := matMul_assoc _ _ _
          _ = matMul G₁ (matMul (matMul r₂.2 G₂) r₁.2) := by rw [← matMul_assoc r₂.2 G₂ r₁.2]
          _ = matMul G₁ r₁.2 := by rw [hCG₂, matMul_id_left]
          _ = idMat n := hGC₁
      · calc matMul (matMul G₂ r₁.2) (matMul G₁ r₂.2)
            = matMul G₂ (matMul r₁.2 (matMul G₁ r₂.2)) := matMul_assoc _ _ _
          _ = matMul G₂ (matMul (matMul r₁.2 G₁) r₂.2) := by rw [← matMul_assoc r₁.2 G₁ r₂.2]
          _ = matMul G₂ r₂.2 := by rw [hCG₁, matMul_id_left]
          _ = idMat n := hGC₂
      · rw [← matMul_assoc, hCG₁, matMul_id_left]
      · calc matMul (matMul (matTranspose (matMul G₁ r₂.2)) r₁.1) (matMul G₁ r₂.2)
            = matMul (matMul (matMul (matTranspose r₂.2) (matTranspose G₁)) r₁.1) (matMul G₁ r₂.2) := by
                rw [matTranspose_mul]
          _ = matMul (matMul (matTranspose r₂.2) (matMul (matTranspose G₁) (matMul (matTranspose r₁.2) (matMul B₀ r₁.2)))) (matMul G₁ r₂.2) := by
                rw [← hdual₁, matMul_assoc (matTranspose r₁.2) B₀ r₁.2, matMul_assoc (matTranspose r₂.2) (matTranspose G₁) _]
          _ = matMul (matMul (matTranspose r₂.2) (matMul (matMul (matTranspose G₁) (matTranspose r₁.2)) (matMul B₀ r₁.2))) (matMul G₁ r₂.2) := by
                rw [← matMul_assoc (matTranspose G₁) (matTranspose r₁.2) (matMul B₀ r₁.2)]
          _ = matMul (matMul (matTranspose r₂.2) (matMul (matTranspose (matMul r₁.2 G₁)) (matMul B₀ r₁.2))) (matMul G₁ r₂.2) := by
                rw [← matTranspose_mul]
          _ = matMul (matMul (matTranspose r₂.2) (matMul B₀ r₁.2)) (matMul G₁ r₂.2) := by
                rw [hCG₁, matTranspose_id, matMul_id_left]
          _ = matMul (matMul (matTranspose r₂.2) B₀) (matMul r₁.2 (matMul G₁ r₂.2)) := by
                rw [← matMul_assoc (matTranspose r₂.2) B₀ r₁.2, matMul_assoc (matMul (matTranspose r₂.2) B₀) r₁.2 _]
          _ = matMul (matMul (matTranspose r₂.2) B₀) (matMul (matMul r₁.2 G₁) r₂.2) := by
                rw [← matMul_assoc r₁.2 G₁ r₂.2]
          _ = r₂.1 := by rw [hCG₁, matMul_id_left, hdual₂]
  · -- Part 2
    intro n hn
    refine ⟨prefixList n (n - 2), ?_⟩
    obtain ⟨hsc, hmut⟩ := mutateSeq_prefixList n (n - 2) hn (by omega)
    refine ⟨hsc, ?_⟩
    rw [hmut]
    exact ⟨stepB_final_acyclic n hn, stepC_entries n (n - 2), stepC_bgz_congr n hn⟩
  · -- Part 3
    intro n hn a l hl1 hln sgn hsgn
    have hn0 : 0 < n := by omega
    have ht2 : (l - 1) + 2 ≤ n := by omega
    obtain ⟨hsc0, hmut0⟩ := mutateSeq_prefixList n (l - 1) hn ht2
    let σ := unrot n hn0 a
    let σinv := rot n hn0 a
    have h1 : ∀ i, σ (σinv i) = i := unrot_rot n hn0 a
    have h2 : ∀ i, σinv (σ i) = i := rot_unrot n hn0 a
    have hliftB : liftMat σ (cycleB n) = cycleB n := liftMat_cycleB n hn0 a
    have hliftI : liftMat σ (idMat n) = idMat n := liftMat_idMat n hn0 a
    rcases hsgn with rfl | rfl
    · refine ⟨(prefixList n (l - 1)).map σinv, σinv ⟨l - 1, by omega⟩, ?_, ?_, ?_⟩
      · rw [List.length_map, prefixList_length n (l - 1) (by omega)]
        omega
      · rw [← hliftB, ← hliftI, isSignCoherentSeq_liftMat σ σinv h1 h2]
        exact hsc0
      · intro i
        have hseq := mutateSeq_liftMat σ σinv h1 h2 (prefixList n (l - 1)) (cycleB n) (idMat n)
        rw [hliftB, hliftI, hmut0] at hseq
        rw [hseq]
        dsimp [liftMat]
        rw [h1 ⟨l - 1, by omega⟩]
        rw [stepC_col_arc0 n l hl1 hln (σ i)]
        simp only [σ, unrot, cyclicArcVec]
        omega
    · let ks0 := prefixList n (l - 1) ++ [⟨l - 1, by omega⟩]
      refine ⟨ks0.map σinv, σinv ⟨l - 1, by omega⟩, ?_, ?_, ?_⟩
      · rw [List.length_map]
        simp only [ks0, List.length_append, List.length_cons, List.length_nil]
        rw [prefixList_length n (l - 1) (by omega)]
        omega
      · rw [← hliftB, ← hliftI, isSignCoherentSeq_liftMat σ σinv h1 h2]
        dsimp [ks0]
        rw [isSignCoherentSeq_append, hmut0]
        refine ⟨hsc0, ?_⟩
        simp only [IsSignCoherentSeq, IsSignCoherentCol, and_true]
        left
        exact stepC_col_t_nonneg n (l - 1) (by omega)
      · intro i
        have hseq := mutateSeq_liftMat σ σinv h1 h2 ks0 (cycleB n) (idMat n)
        rw [hliftB, hliftI] at hseq
        rw [hseq]
        dsimp [liftMat]
        rw [h1 ⟨l - 1, by omega⟩]
        dsimp [ks0]
        rw [mutateSeq_append, hmut0]
        simp only [mutateSeq, mutateC, ↓reduceIte]
        rw [stepC_col_arc0 n l hl1 hln (σ i)]
        simp only [σ, unrot, cyclicArcVec]
        split_ifs <;> omega
  · -- Part 4
    intro n hn
    have hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide) hn
    refine ⟨cycleQuadForm_ones hn0, ?_, ?_⟩
    · intro v hv
      constructor
      · intro hq
        exact cycleQuadForm_eq_one_imp_arc hn0 v hv hq
      · rintro ⟨a, l, hl1, hln, rfl⟩
        exact cycleQuadForm_arc hn0 a l hl1 hln
    · intro v hv
      have hneg01 : ∀ i, (-v i) = 0 ∨ (-v i) = 1 := by
        intro i; rcases hv i with h | h <;> [left; right] <;> omega
      rw [← cycleQuadForm_neg hn0 v]
      constructor
      · intro hq
        obtain ⟨a, l, hl1, hln, heq⟩ := cycleQuadForm_eq_one_imp_arc hn0 (fun i => -v i) hneg01 hq
        refine ⟨a, l, hl1, hln, ?_⟩
        funext i
        have hi := congrFun heq i
        omega
      · rintro ⟨a, l, hl1, hln, rfl⟩
        have hneg_eq : (fun i => -(-(cyclicArcVec n a l i))) = cyclicArcVec n a l := by
          funext i; omega
        rw [hneg_eq]
        exact cycleQuadForm_arc hn0 a l hl1 hln


