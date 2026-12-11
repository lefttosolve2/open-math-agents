import OMAStatements.S_mo_309375

-- Proof by kent234535 (Codex), recovered from closed PR #248694 (rejected only for filing order).

namespace OMA.P_mo_309375

private lemma dec_em (P : Prop) [Decidable P] : P ∨ ¬ P :=
  match inferInstanceAs (Decidable P) with
  | isTrue h => Or.inl h
  | isFalse h => Or.inr h

open OMA.S_mo_309375

/-! ## Section 1: Elementary lemmas for FieldData, KMod, shift, and signAct -/

private lemma f_add_zero (k : FieldData) (x : k.Carrier) : k.add x k.zero = x := by
  rw [k.add_comm, k.zero_add]

private lemma f_add_right_neg (k : FieldData) (x : k.Carrier) : k.add x (k.neg x) = k.zero := by
  rw [k.add_comm, k.add_left_neg]

private lemma f_add_left_cancel (k : FieldData) {x y z : k.Carrier}
    (h : k.add x y = k.add x z) : y = z := by
  have h1 := congrArg (k.add (k.neg x)) h
  rw [← k.add_assoc, ← k.add_assoc, k.add_left_neg, k.zero_add, k.zero_add] at h1
  exact h1

private lemma f_mul_one (k : FieldData) (x : k.Carrier) : k.mul x k.one = x := by
  rw [k.mul_comm, k.one_mul]

private lemma f_right_distrib (k : FieldData) (x y z : k.Carrier) :
    k.mul (k.add x y) z = k.add (k.mul x z) (k.mul y z) := by
  rw [k.mul_comm, k.left_distrib, k.mul_comm z x, k.mul_comm z y]

private lemma f_mul_zero (k : FieldData) (x : k.Carrier) : k.mul x k.zero = k.zero := by
  apply f_add_left_cancel k (x := k.mul x k.zero)
  rw [← k.left_distrib, k.zero_add, f_add_zero]

private lemma f_zero_mul (k : FieldData) (x : k.Carrier) : k.mul k.zero x = k.zero := by
  rw [k.mul_comm, f_mul_zero]

private lemma f_mul_neg (k : FieldData) (x y : k.Carrier) :
    k.mul x (k.neg y) = k.neg (k.mul x y) := by
  apply f_add_left_cancel k (x := k.mul x y)
  rw [← k.left_distrib, f_add_right_neg, f_mul_zero, f_add_right_neg]

private lemma f_neg_mul (k : FieldData) (x y : k.Carrier) :
    k.mul (k.neg x) y = k.neg (k.mul x y) := by
  rw [k.mul_comm, f_mul_neg, k.mul_comm]

private lemma m_add_zero {k : FieldData} (M : KMod k) (x : M.Carrier) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private lemma m_add_right_neg {k : FieldData} (M : KMod k) (x : M.Carrier) :
    M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private lemma m_add_left_cancel {k : FieldData} (M : KMod k) {x y z : M.Carrier}
    (h : M.add x y = M.add x z) : y = z := by
  have h1 := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h1
  exact h1

private lemma m_neg_eq_of_add_eq_zero {k : FieldData} (M : KMod k) {x y : M.Carrier}
    (h : M.add x y = M.zero) : y = M.neg x := by
  apply m_add_left_cancel M (x := x)
  rw [h, m_add_right_neg]

private lemma m_neg_zero {k : FieldData} (M : KMod k) : M.neg M.zero = M.zero :=
  (m_neg_eq_of_add_eq_zero M (M.zero_add M.zero)).symm

private lemma m_neg_neg {k : FieldData} (M : KMod k) (x : M.Carrier) :
    M.neg (M.neg x) = x :=
  (m_neg_eq_of_add_eq_zero M (M.add_left_neg x)).symm

private lemma m_neg_add {k : FieldData} (M : KMod k) (x y : M.Carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  apply (m_neg_eq_of_add_eq_zero M ?_).symm
  rw [M.add_assoc, ← M.add_assoc y (M.neg x) (M.neg y), M.add_comm y (M.neg x),
    M.add_assoc, m_add_right_neg, m_add_zero, m_add_right_neg]

private lemma m_zero_smul {k : FieldData} (M : KMod k) (x : M.Carrier) :
    M.smul k.zero x = M.zero := by
  apply m_add_left_cancel M (x := M.smul k.zero x)
  rw [← M.add_smul, k.zero_add, m_add_zero]

private lemma m_smul_zero {k : FieldData} (M : KMod k) (a : k.Carrier) :
    M.smul a M.zero = M.zero := by
  apply m_add_left_cancel M (x := M.smul a M.zero)
  rw [← M.smul_add, M.zero_add, m_add_zero]

private lemma m_smul_neg {k : FieldData} (M : KMod k) (a : k.Carrier) (x : M.Carrier) :
    M.smul a (M.neg x) = M.neg (M.smul a x) := by
  apply m_neg_eq_of_add_eq_zero M
  rw [← M.smul_add, m_add_right_neg, m_smul_zero]

private lemma m_add_comm4 {k : FieldData} (M : KMod k) (a b c d : M.Carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc, ← M.add_assoc b c d, M.add_comm b c, M.add_assoc c b d, ← M.add_assoc]

private lemma d_zero {k : FieldData} (X : ChainComplex k) (n : Int) :
    X.d n (X.mod n).zero = (X.mod (n + 1)).zero := by
  apply m_add_left_cancel (X.mod (n + 1)) (x := X.d n (X.mod n).zero)
  rw [← X.d_add, (X.mod n).zero_add, m_add_zero]

private lemma d_neg {k : FieldData} (X : ChainComplex k) (n : Int) (x : (X.mod n).Carrier) :
    X.d n ((X.mod n).neg x) = (X.mod (n + 1)).neg (X.d n x) := by
  apply m_neg_eq_of_add_eq_zero (X.mod (n + 1))
  rw [← X.d_add, m_add_right_neg, d_zero]

private lemma shift_rfl {ι : Type _} {C : ι → Type _} {a : ι} (x : C a) :
    shift (C := C) rfl x = x := rfl

private lemma shift_trans {ι : Type _} {C : ι → Type _} {a b c : ι}
    (h1 : a = b) (h2 : b = c) (x : C a) :
    shift (C := C) h2 (shift (C := C) h1 x) = shift (C := C) (h1.trans h2) x := by
  subst h1; subst h2; rfl

private lemma shift_add {k : FieldData} (M : Int → KMod k) {a b : Int} (h : a = b)
    (x y : (M a).Carrier) :
    shift (C := fun d => (M d).Carrier) h ((M a).add x y) =
      (M b).add (shift (C := fun d => (M d).Carrier) h x)
        (shift (C := fun d => (M d).Carrier) h y) := by
  subst h; rfl

private lemma shift_neg {k : FieldData} (M : Int → KMod k) {a b : Int} (h : a = b)
    (x : (M a).Carrier) :
    shift (C := fun d => (M d).Carrier) h ((M a).neg x) =
      (M b).neg (shift (C := fun d => (M d).Carrier) h x) := by
  subst h; rfl

private lemma shift_smul {k : FieldData} (M : Int → KMod k) {a b : Int} (h : a = b)
    (c : k.Carrier) (x : (M a).Carrier) :
    shift (C := fun d => (M d).Carrier) h ((M a).smul c x) =
      (M b).smul c (shift (C := fun d => (M d).Carrier) h x) := by
  subst h; rfl

private lemma shift_zero {k : FieldData} (M : Int → KMod k) {a b : Int} (h : a = b) :
    shift (C := fun d => (M d).Carrier) h (M a).zero = (M b).zero := by
  subst h; rfl

private lemma shift_signAct {k : FieldData} (M : Int → KMod k) {a b : Int} (h : a = b)
    (m : Int) (x : (M a).Carrier) :
    shift (C := fun d => (M d).Carrier) h (signAct (M a) m x) =
      signAct (M b) m (shift (C := fun d => (M d).Carrier) h x) := by
  subst h; rfl

private lemma shift_d {k : FieldData} (X : ChainComplex k) {a b : Int} (h : a = b)
    (x : (X.mod a).Carrier) :
    shift (C := fun d => (X.mod d).Carrier) (congrArg (· + 1) h) (X.d a x) =
      X.d b (shift (C := fun d => (X.mod d).Carrier) h x) := by
  subst h; rfl

private lemma signAct_zero_int {k : FieldData} (M : KMod k) (x : M.Carrier) :
    signAct M 0 x = x := rfl

private lemma signAct_zero {k : FieldData} (M : KMod k) (m : Int) :
    signAct M m M.zero = M.zero := by
  unfold signAct
  split
  · rfl
  · exact m_neg_zero M

private lemma signAct_add {k : FieldData} (M : KMod k) (m : Int) (x y : M.Carrier) :
    signAct M m (M.add x y) = M.add (signAct M m x) (signAct M m y) := by
  unfold signAct
  split
  · rfl
  · exact m_neg_add M x y

private lemma signAct_neg {k : FieldData} (M : KMod k) (m : Int) (x : M.Carrier) :
    signAct M m (M.neg x) = M.neg (signAct M m x) := by
  unfold signAct
  split
  · rfl
  · rfl

private lemma signAct_smul {k : FieldData} (M : KMod k) (m : Int) (a : k.Carrier) (x : M.Carrier) :
    signAct M m (M.smul a x) = M.smul a (signAct M m x) := by
  unfold signAct
  split
  · rfl
  · exact (m_smul_neg M a x).symm

private lemma signAct_succ {k : FieldData} (M : KMod k) (m : Int) (x : M.Carrier) :
    signAct M (m + 1) x = M.neg (signAct M m x) := by
  unfold signAct
  split
  · rename_i h1
    split
    · rename_i h2; omega
    · exact (m_neg_neg M x).symm
  · rename_i h1
    split
    · rfl
    · rename_i h2; omega

private lemma signAct_add_int {k : FieldData} (M : KMod k) (m n : Int) (x : M.Carrier) :
    signAct M (m + n) x = signAct M m (signAct M n x) := by
  unfold signAct
  split
  · rename_i hmn
    split
    · rename_i hm
      split
      · rfl
      · rename_i hn; omega
    · rename_i hm
      split
      · rename_i hn; omega
      · exact (m_neg_neg M x).symm
  · rename_i hmn
    split
    · rename_i hm
      split
      · rename_i hn; omega
      · rfl
    · rename_i hm
      split
      · rfl
      · rename_i hn; omega

private lemma signAct_mul_right_succ {k : FieldData} (M : KMod k) (n m : Int) (x : M.Carrier) :
    signAct M (n * (m + 1)) x = signAct M (n * m) (signAct M n x) := by
  rw [Int.mul_add, Int.mul_one, signAct_add_int]

private lemma signAct_mul_left_succ {k : FieldData} (M : KMod k) (n m : Int) (x : M.Carrier) :
    signAct M ((n + 1) * m) x = signAct M (n * m) (signAct M m x) := by
  rw [Int.add_mul, Int.one_mul, signAct_add_int]

private lemma signAct_d {k : FieldData} (X : ChainComplex k) (m n : Int) (x : (X.mod n).Carrier) :
    X.d n (signAct (X.mod n) m x) = signAct (X.mod (n + 1)) m (X.d n x) := by
  unfold signAct
  split
  · rfl
  · exact d_neg X n x

private lemma gact_zero {k : FieldData} {G : FinGroup} (X : GChainComplex k G) (g : G.Carrier) (n : Int) :
    X.act g n (X.complex.mod n).zero = (X.complex.mod n).zero := by
  apply m_add_left_cancel (X.complex.mod n) (x := X.act g n (X.complex.mod n).zero)
  rw [← X.act_add, (X.complex.mod n).zero_add, m_add_zero]

private lemma gact_neg {k : FieldData} {G : FinGroup} (X : GChainComplex k G)
    (g : G.Carrier) (n : Int) (x : (X.complex.mod n).Carrier) :
    X.act g n ((X.complex.mod n).neg x) = (X.complex.mod n).neg (X.act g n x) := by
  apply m_neg_eq_of_add_eq_zero (X.complex.mod n)
  rw [← X.act_add, m_add_right_neg, gact_zero]

private lemma gact_signAct {k : FieldData} {G : FinGroup} (X : GChainComplex k G)
    (g : G.Carrier) (m n : Int) (x : (X.complex.mod n).Carrier) :
    X.act g n (signAct (X.complex.mod n) m x) = signAct (X.complex.mod n) m (X.act g n x) := by
  unfold signAct
  split
  · rfl
  · exact gact_neg X g n x

private lemma shift_gact {k : FieldData} {G : FinGroup} (X : GChainComplex k G)
    (g : G.Carrier) {a b : Int} (h : a = b) (x : (X.complex.mod a).Carrier) :
    shift (C := fun d => (X.complex.mod d).Carrier) h (X.act g a x) =
      X.act g b (shift (C := fun d => (X.complex.mod d).Carrier) h x) := by
  subst h; rfl

private lemma gHom_zero {k : FieldData} {G : FinGroup} {X Y : GChainComplex k G} {n : Int}
    (f : GHomMap X Y n) (i : Int) :
    f.toFun i (X.complex.mod i).zero = (Y.complex.mod (i + n)).zero := by
  apply m_add_left_cancel (Y.complex.mod (i + n)) (x := f.toFun i (X.complex.mod i).zero)
  rw [← f.map_add, (X.complex.mod i).zero_add, m_add_zero]

private lemma gHom_neg {k : FieldData} {G : FinGroup} {X Y : GChainComplex k G} {n : Int}
    (f : GHomMap X Y n) (i : Int) (x : (X.complex.mod i).Carrier) :
    f.toFun i ((X.complex.mod i).neg x) = (Y.complex.mod (i + n)).neg (f.toFun i x) := by
  apply m_neg_eq_of_add_eq_zero (Y.complex.mod (i + n))
  rw [← f.map_add, m_add_right_neg, gHom_zero]

private lemma gHom_signAct {k : FieldData} {G : FinGroup} {X Y : GChainComplex k G} {n : Int}
    (f : GHomMap X Y n) (m i : Int) (x : (X.complex.mod i).Carrier) :
    f.toFun i (signAct (X.complex.mod i) m x) = signAct (Y.complex.mod (i + n)) m (f.toFun i x) := by
  unfold signAct
  split
  · rfl
  · exact gHom_neg f i x

private lemma gHom_shift {k : FieldData} {G : FinGroup} {X Y : GChainComplex k G} {n : Int}
    (f : GHomMap X Y n) {a b : Int} (h : a = b) (x : (X.complex.mod a).Carrier) :
    shift (C := fun d => (Y.complex.mod d).Carrier) (congrArg (· + n) h) (f.toFun a x) =
      f.toFun b (shift (C := fun d => (X.complex.mod d).Carrier) h x) := by
  subst h; rfl

private lemma dgMod_act_zero_left {k : FieldData} {B : DgCategory.{0} k}
    (F : DgModObj k B) {b₁ b₂ : B.Obj} (m n : Int) (x : ((F.fiber b₁).mod n).Carrier) :
    F.act m n ((B.Hom b₁ b₂).mod m).zero x = ((F.fiber b₂).mod (m + n)).zero := by
  apply m_add_left_cancel ((F.fiber b₂).mod (m + n)) (x := F.act m n ((B.Hom b₁ b₂).mod m).zero x)
  rw [← F.act_add_left, ((B.Hom b₁ b₂).mod m).zero_add, m_add_zero]

private lemma dgMod_act_zero_right {k : FieldData} {B : DgCategory.{0} k}
    (F : DgModObj k B) {b₁ b₂ : B.Obj} (m n : Int) (f : ((B.Hom b₁ b₂).mod m).Carrier) :
    F.act m n f ((F.fiber b₁).mod n).zero = ((F.fiber b₂).mod (m + n)).zero := by
  apply m_add_left_cancel ((F.fiber b₂).mod (m + n)) (x := F.act m n f ((F.fiber b₁).mod n).zero)
  rw [← F.act_add_right, ((F.fiber b₁).mod n).zero_add, m_add_zero]

private lemma dgMod_act_neg_right {k : FieldData} {B : DgCategory.{0} k}
    (F : DgModObj k B) {b₁ b₂ : B.Obj} (m n : Int)
    (f : ((B.Hom b₁ b₂).mod m).Carrier) (x : ((F.fiber b₁).mod n).Carrier) :
    F.act m n f (((F.fiber b₁).mod n).neg x) = ((F.fiber b₂).mod (m + n)).neg (F.act m n f x) := by
  apply m_neg_eq_of_add_eq_zero ((F.fiber b₂).mod (m + n))
  rw [← F.act_add_right, m_add_right_neg, dgMod_act_zero_right]

private lemma dgMod_act_signAct_right {k : FieldData} {B : DgCategory.{0} k}
    (F : DgModObj k B) {b₁ b₂ : B.Obj} (m n r : Int)
    (f : ((B.Hom b₁ b₂).mod m).Carrier) (x : ((F.fiber b₁).mod n).Carrier) :
    F.act m n f (signAct ((F.fiber b₁).mod n) r x) =
      signAct ((F.fiber b₂).mod (m + n)) r (F.act m n f x) := by
  unfold signAct
  split
  · rfl
  · exact dgMod_act_neg_right F m n f x

private lemma dgMod_act_shift_right {k : FieldData} {B : DgCategory.{0} k}
    (F : DgModObj k B) {b₁ b₂ : B.Obj} (m : Int) {n₁ n₂ : Int} (h : n₁ = n₂)
    (f : ((B.Hom b₁ b₂).mod m).Carrier) (x : ((F.fiber b₁).mod n₁).Carrier) :
    shift (C := fun d => ((F.fiber b₂).mod d).Carrier) (congrArg (m + ·) h) (F.act m n₁ f x) =
      F.act m n₂ f (shift (C := fun d => ((F.fiber b₁).mod d).Carrier) h x) := by
  subst h; rfl

private lemma dgModHom_zero {k : FieldData} {B : DgCategory.{0} k} {F G : DgModObj k B} {n : Int}
    (η : DgModHom F G n) (b : B.Obj) (i : Int) :
    η.toFun b i ((F.fiber b).mod i).zero = ((G.fiber b).mod (i + n)).zero := by
  apply m_add_left_cancel ((G.fiber b).mod (i + n)) (x := η.toFun b i ((F.fiber b).mod i).zero)
  rw [← η.map_add, ((F.fiber b).mod i).zero_add, m_add_zero]

private lemma dgModHom_neg {k : FieldData} {B : DgCategory.{0} k} {F G : DgModObj k B} {n : Int}
    (η : DgModHom F G n) (b : B.Obj) (i : Int) (x : ((F.fiber b).mod i).Carrier) :
    η.toFun b i (((F.fiber b).mod i).neg x) = ((G.fiber b).mod (i + n)).neg (η.toFun b i x) := by
  apply m_neg_eq_of_add_eq_zero ((G.fiber b).mod (i + n))
  rw [← η.map_add, m_add_right_neg, dgModHom_zero]

private lemma dgModHom_signAct {k : FieldData} {B : DgCategory.{0} k} {F G : DgModObj k B} {n : Int}
    (η : DgModHom F G n) (b : B.Obj) (r i : Int) (x : ((F.fiber b).mod i).Carrier) :
    η.toFun b i (signAct ((F.fiber b).mod i) r x) =
      signAct ((G.fiber b).mod (i + n)) r (η.toFun b i x) := by
  unfold signAct
  split
  · rfl
  · exact dgModHom_neg η b i x

private lemma dgModHom_shift {k : FieldData} {B : DgCategory.{0} k} {F G : DgModObj k B} {n : Int}
    (η : DgModHom F G n) (b : B.Obj) {a c : Int} (h : a = c) (x : ((F.fiber b).mod a).Carrier) :
    shift (C := fun d => ((G.fiber b).mod d).Carrier) (congrArg (· + n) h) (η.toFun b a x) =
      η.toFun b c (shift (C := fun d => ((F.fiber b).mod d).Carrier) h x) := by
  subst h; rfl

/-! ## Section 2: Finite sums, reindexing, Fubini, and product finite groups -/

private def fieldAsKMod (k : FieldData) : KMod k where
  Carrier := k.Carrier
  zero := k.zero
  add := k.add
  neg := k.neg
  smul := k.mul
  add_assoc := k.add_assoc
  add_comm := k.add_comm
  zero_add := k.zero_add
  add_left_neg := k.add_left_neg
  smul_add := k.left_distrib
  add_smul := f_right_distrib k
  mul_smul := k.mul_assoc
  one_smul := k.one_mul

private lemma fieldFinSum_eq_modFinSum (k : FieldData) :
    ∀ {n : Nat} (f : Fin n → k.Carrier), fieldFinSum k f = modFinSum (fieldAsKMod k) f
  | 0, _ => rfl
  | _ + 1, f => congrArg (fun s => k.add s (f (Fin.last _))) (fieldFinSum_eq_modFinSum k _)

private lemma modFinSum_congr {k : FieldData} (M : KMod k) :
    ∀ {n : Nat} {f g : Fin n → M.Carrier}, (∀ i, f i = g i) → modFinSum M f = modFinSum M g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
      simp only [modFinSum, h (Fin.last _)]
      rw [modFinSum_congr M (fun i => h i.castSucc)]

private lemma modFinSum_zero {k : FieldData} (M : KMod k) :
    ∀ {n : Nat}, modFinSum M (n := n) (fun _ => M.zero) = M.zero
  | 0 => rfl
  | _ + 1 => by simp only [modFinSum, modFinSum_zero M, M.zero_add]

private lemma modFinSum_add {k : FieldData} (M : KMod k) :
    ∀ {n : Nat} (f g : Fin n → M.Carrier),
      modFinSum M (fun i => M.add (f i) (g i)) = M.add (modFinSum M f) (modFinSum M g)
  | 0, _, _ => (M.zero_add M.zero).symm
  | _ + 1, f, g => by
      simp only [modFinSum]
      rw [modFinSum_add M, m_add_comm4]

private lemma modFinSum_smul {k : FieldData} (M : KMod k) (a : k.Carrier) :
    ∀ {n : Nat} (f : Fin n → M.Carrier),
      modFinSum M (fun i => M.smul a (f i)) = M.smul a (modFinSum M f)
  | 0, _ => (m_smul_zero M a).symm
  | _ + 1, f => by
      simp only [modFinSum]
      rw [modFinSum_smul M a, M.smul_add]

private lemma modFinSum_map {k : FieldData} (M N : KMod k) (L : M.Carrier → N.Carrier)
    (h0 : L M.zero = N.zero) (hadd : ∀ x y, L (M.add x y) = N.add (L x) (L y)) :
    ∀ {n : Nat} (f : Fin n → M.Carrier), L (modFinSum M f) = modFinSum N (fun i => L (f i))
  | 0, _ => h0
  | _ + 1, f => by
      simp only [modFinSum]
      rw [hadd, modFinSum_map M N L h0 hadd]

private lemma modFinSum_comm {k : FieldData} (M : KMod k) :
    ∀ {a b : Nat} (f : Fin a → Fin b → M.Carrier),
      modFinSum M (fun i => modFinSum M (fun j => f i j)) =
        modFinSum M (fun j => modFinSum M (fun i => f i j))
  | 0, _, _ => (modFinSum_zero M).symm
  | _ + 1, _, f => by
      simp only [modFinSum]
      rw [modFinSum_comm M, ← modFinSum_add M]

private lemma fin_val_lt_of_ne_last {n : Nat} {i : Fin (n + 1)} (h : i ≠ Fin.last n) :
    i.val < n :=
  Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun hv => h (Fin.ext hv))

private lemma modFinSum_ite_eq {k : FieldData} (M : KMod k) :
    ∀ {n : Nat} (i₀ : Fin n) (v : M.Carrier),
      modFinSum M (fun i => if i = i₀ then v else M.zero) = v
  | 0, i₀, _ => Fin.elim0 i₀
  | n + 1, i₀, v => by
      simp only [modFinSum]
      rcases dec_em (Fin.last n = i₀) with hlast | hlast
      · subst hlast
        have hzero : modFinSum M (fun i : Fin n => if i.castSucc = Fin.last n then v else M.zero) = M.zero := by
          trans modFinSum M (fun _ : Fin n => M.zero)
          · apply modFinSum_congr M
            intro i
            have hne : i.castSucc ≠ Fin.last n := by
              intro h; have hv := congrArg Fin.val h; simp at hv; omega
            simp [hne]
          · exact modFinSum_zero M
        rw [hzero, if_pos rfl, M.zero_add]
      · have hlt : i₀.val < n := fin_val_lt_of_ne_last (Ne.symm hlast)
        let j₀ : Fin n := ⟨i₀.val, hlt⟩
        have hj0 : j₀.castSucc = i₀ := Fin.ext rfl
        rw [if_neg hlast, m_add_zero]
        trans modFinSum M (fun i : Fin n => if i = j₀ then v else M.zero)
        · apply modFinSum_congr M
          intro i
          rcases dec_em (i = j₀) with hi | hi
          · subst hi; rw [if_pos hj0, if_pos rfl]
          · have hne : i.castSucc ≠ i₀ := by
              intro h; apply hi; apply Fin.ext
              have hv := congrArg Fin.val h; exact hv
            rw [if_neg hne, if_neg hi]
        · exact modFinSum_ite_eq M j₀ v

private lemma modFinSum_split_at {k : FieldData} (M : KMod k) :
    ∀ {n : Nat} (i₀ : Fin n) (f : Fin n → M.Carrier),
      modFinSum M f = M.add (modFinSum M (fun i => if i = i₀ then M.zero else f i)) (f i₀)
  | 0, i₀, _ => Fin.elim0 i₀
  | n + 1, i₀, f => by
      simp only [modFinSum]
      rcases dec_em (Fin.last n = i₀) with hlast | hlast
      · subst hlast
        rw [if_pos rfl, m_add_zero]
        congr 1
        apply modFinSum_congr M
        intro i
        have hne : i.castSucc ≠ Fin.last n := by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega
        rw [if_neg hne]
      · have hlt : i₀.val < n := fin_val_lt_of_ne_last (Ne.symm hlast)
        let j₀ : Fin n := ⟨i₀.val, hlt⟩
        have hj0 : j₀.castSucc = i₀ := Fin.ext rfl
        rw [if_neg hlast, modFinSum_split_at M j₀ (fun i => f i.castSucc),
          M.add_assoc, M.add_comm (f j₀.castSucc) (f (Fin.last n)), ← M.add_assoc, hj0]
        congr 1; congr 1
        apply modFinSum_congr M
        intro i
        rcases dec_em (i = j₀) with hi | hi
        · subst hi; rw [if_pos rfl, if_pos hj0]
        · have hne : i.castSucc ≠ i₀ := by
            intro h; apply hi; apply Fin.ext; exact (congrArg Fin.val h : i.val = i₀.val)
          rw [if_neg hi, if_neg hne]

private def swapFin {n : Nat} (a b : Fin n) : Fin n ≃ Fin n where
  toFun := fun i => if i = a then b else if i = b then a else i
  invFun := fun i => if i = a then b else if i = b then a else i
  left_inv := by
    intro i
    rcases dec_em (i = a) with ha | ha
    · subst ha
      rcases dec_em (i = b) with hab | hab
      · subst hab; simp
      · simp [Ne.symm hab]
    · rcases dec_em (i = b) with hb | hb
      · subst hb; simp
      · simp [ha, hb]
  right_inv := by
    intro i
    rcases dec_em (i = a) with ha | ha
    · subst ha
      rcases dec_em (i = b) with hab | hab
      · subst hab; simp
      · simp [Ne.symm hab]
    · rcases dec_em (i = b) with hb | hb
      · subst hb; simp
      · simp [ha, hb]

private lemma modFinSum_swapLast {k : FieldData} (M : KMod k) {n : Nat}
    (j₀ : Fin (n + 1)) (f : Fin (n + 1) → M.Carrier) :
    modFinSum M (fun i => f (swapFin j₀ (Fin.last n) i)) = modFinSum M f := by
  rcases dec_em (j₀ = Fin.last n) with hlast | hlast
  · subst hlast
    apply modFinSum_congr M
    intro i
    simp [swapFin]
    split <;> simp_all
  · rw [modFinSum_split_at M j₀ f]
    simp only [modFinSum]
    have hsw_last : swapFin j₀ (Fin.last n) (Fin.last n) = j₀ := by
      simp [swapFin, Ne.symm hlast]
    rw [hsw_last]
    congr 1
    have hlt : j₀.val < n := fin_val_lt_of_ne_last hlast
    let j₀' : Fin n := ⟨j₀.val, hlt⟩
    have hj0' : j₀'.castSucc = j₀ := Fin.ext rfl
    rw [modFinSum_split_at M j₀' (fun i : Fin n => f (swapFin j₀ (Fin.last n) i.castSucc))]
    have hsw_j0 : swapFin j₀ (Fin.last n) j₀'.castSucc = Fin.last n := by
      rw [hj0']; simp [swapFin]
    rw [hsw_j0, if_neg (Ne.symm hlast)]
    congr 1
    apply modFinSum_congr M
    intro i
    rcases dec_em (i = j₀') with hi | hi
    · subst hi; rw [if_pos rfl, if_pos hj0']
    · have hne1 : i.castSucc ≠ j₀ := by
        intro h; apply hi; apply Fin.ext; exact (congrArg Fin.val h : i.val = j₀.val)
      have hne2 : i.castSucc ≠ Fin.last n := by
        intro h; have hv := congrArg Fin.val h; simp at hv; omega
      rw [if_neg hi, if_neg hne1]
      simp [swapFin, hne1, hne2]

private lemma modFinSum_equiv {k : FieldData} (M : KMod k) :
    ∀ {n : Nat} (e : Fin n ≃ Fin n) (f : Fin n → M.Carrier),
      modFinSum M (fun i => f (e i)) = modFinSum M f
  | 0, _, _ => rfl
  | n + 1, e, f => by
      let j₀ := e (Fin.last n)
      let e1 : Fin (n + 1) ≃ Fin (n + 1) := e.trans (swapFin j₀ (Fin.last n))
      have he1_last : e1 (Fin.last n) = Fin.last n := by
        change swapFin j₀ (Fin.last n) (e (Fin.last n)) = Fin.last n
        simp [swapFin, j₀]
      have he1_lt : ∀ i : Fin n, (e1 i.castSucc).val < n := by
        intro i
        have hne : e1 i.castSucc ≠ Fin.last n := by
          intro h
          have hinj := e1.injective (h.trans he1_last.symm)
          have hv := congrArg Fin.val hinj; simp at hv; omega
        exact fin_val_lt_of_ne_last hne
      have he1_symm_last : e1.symm (Fin.last n) = Fin.last n := by
        apply e1.injective; rw [e1.apply_symm_apply, he1_last]
      have he1_symm_lt : ∀ i : Fin n, (e1.symm i.castSucc).val < n := by
        intro i
        have hne : e1.symm i.castSucc ≠ Fin.last n := by
          intro h
          have hinj := e1.symm.injective (h.trans he1_symm_last.symm)
          have hv := congrArg Fin.val hinj; simp at hv; omega
        exact fin_val_lt_of_ne_last hne
      let e' : Fin n ≃ Fin n :=
        { toFun := fun i => ⟨(e1 i.castSucc).val, he1_lt i⟩
          invFun := fun i => ⟨(e1.symm i.castSucc).val, he1_symm_lt i⟩
          left_inv := fun i => by
            apply Fin.ext
            have h1 : (⟨(e1 i.castSucc).val, he1_lt i⟩ : Fin n).castSucc = e1 i.castSucc :=
              Fin.ext rfl
            change (e1.symm (⟨(e1 i.castSucc).val, he1_lt i⟩ : Fin n).castSucc).val = i.val
            rw [h1, e1.symm_apply_apply]; rfl
          right_inv := fun i => by
            apply Fin.ext
            have h1 : (⟨(e1.symm i.castSucc).val, he1_symm_lt i⟩ : Fin n).castSucc = e1.symm i.castSucc :=
              Fin.ext rfl
            change (e1 (⟨(e1.symm i.castSucc).val, he1_symm_lt i⟩ : Fin n).castSucc).val = i.val
            rw [h1, e1.apply_symm_apply]; rfl }
      let g : Fin (n + 1) → M.Carrier := fun i => f (swapFin j₀ (Fin.last n) i)
      have hg : ∀ i, f (e i) = g (e1 i) := by
        intro i
        exact congrArg f ((swapFin j₀ (Fin.last n)).left_inv (e i)).symm
      rw [modFinSum_congr M hg]
      trans modFinSum M g
      · simp only [modFinSum, he1_last]
        congr 1
        have hcast : ∀ i : Fin n, g (e1 i.castSucc) = g (e' i).castSucc := fun _ => rfl
        rw [modFinSum_congr M hcast]
        exact modFinSum_equiv M e' (fun i => g i.castSucc)
      · exact modFinSum_swapLast M j₀ f

private lemma gSum_congr {k : FieldData} (G : FinGroup) (M : KMod k)
    {f g : G.Carrier → M.Carrier} (h : ∀ x, f x = g x) : gSum G M f = gSum G M g :=
  modFinSum_congr M (fun i => h (G.equivFin.symm i))

private lemma gSum_zero {k : FieldData} (G : FinGroup) (M : KMod k) :
    gSum G M (fun _ => M.zero) = M.zero :=
  modFinSum_zero M

private lemma gSum_add {k : FieldData} (G : FinGroup) (M : KMod k)
    (f g : G.Carrier → M.Carrier) :
    gSum G M (fun x => M.add (f x) (g x)) = M.add (gSum G M f) (gSum G M g) :=
  modFinSum_add M _ _

private lemma gSum_smul {k : FieldData} (G : FinGroup) (M : KMod k)
    (a : k.Carrier) (f : G.Carrier → M.Carrier) :
    gSum G M (fun x => M.smul a (f x)) = M.smul a (gSum G M f) :=
  modFinSum_smul M a _

private lemma gSum_map {k : FieldData} (G : FinGroup) (M N : KMod k)
    (L : M.Carrier → N.Carrier) (h0 : L M.zero = N.zero)
    (hadd : ∀ x y, L (M.add x y) = N.add (L x) (L y))
    (f : G.Carrier → M.Carrier) :
    L (gSum G M f) = gSum G N (fun x => L (f x)) :=
  modFinSum_map M N L h0 hadd _

private lemma gSum_comm {k : FieldData} (G H : FinGroup) (M : KMod k)
    (f : G.Carrier → H.Carrier → M.Carrier) :
    gSum G M (fun g => gSum H M (fun h => f g h)) =
      gSum H M (fun h => gSum G M (fun g => f g h)) :=
  modFinSum_comm M _

private lemma gSum_equiv {k : FieldData} (G : FinGroup) (M : KMod k)
    (e : G.Carrier ≃ G.Carrier) (f : G.Carrier → M.Carrier) :
    gSum G M (fun g => f (e g)) = gSum G M f := by
  let ef : Fin G.order ≃ Fin G.order := (G.equivFin.symm.trans e).trans G.equivFin
  have h : ∀ i : Fin G.order, f (e (G.equivFin.symm i)) = f (G.equivFin.symm (ef i)) := by
    intro i; simp [ef]
  unfold gSum
  rw [modFinSum_congr M h]
  exact modFinSum_equiv M ef (fun i => f (G.equivFin.symm i))

private lemma gSum_mul_left {k : FieldData} (G : FinGroup) (M : KMod k)
    (g₀ : G.Carrier) (f : G.Carrier → M.Carrier) :
    gSum G M (fun g => f (G.mul g₀ g)) = gSum G M f := by
  let e : G.Carrier ≃ G.Carrier :=
    { toFun := fun g => G.mul g₀ g
      invFun := fun g => G.mul (G.inv g₀) g
      left_inv := fun g => by dsimp only; rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul]
      right_inv := fun g => by dsimp only; rw [← G.mul_assoc, G.mul_inv_cancel, G.one_mul] }
  exact gSum_equiv G M e f

private lemma gSum_ite_eq {k : FieldData} (G : FinGroup) (M : KMod k)
    (g₀ : G.Carrier) (v : M.Carrier) :
    gSum G M (fun g => if G.equivFin g = G.equivFin g₀ then v else M.zero) = v := by
  unfold gSum
  have h : ∀ i : Fin G.order,
      (if G.equivFin (G.equivFin.symm i) = G.equivFin g₀ then v else M.zero) =
      (if i = G.equivFin g₀ then v else M.zero) := by
    intro i; rw [G.equivFin.apply_symm_apply]
  rw [modFinSum_congr M h]
  exact modFinSum_ite_eq M (G.equivFin g₀) v

private lemma gSum_delta_smul {k : FieldData} (G : FinGroup) (M : KMod k)
    (g₀ : G.Carrier) (f : G.Carrier → M.Carrier) :
    gSum G M (fun g => M.smul (deltaG k G g₀ g) (f g)) = f g₀ := by
  trans gSum G M (fun g => if G.equivFin g = G.equivFin g₀ then f g₀ else M.zero)
  · apply gSum_congr G M
    intro g
    unfold deltaG
    rcases dec_em (G.equivFin g = G.equivFin g₀) with h | h
    · have hg : g = g₀ := G.equivFin.injective h
      subst hg; rw [if_pos h, if_pos h, M.one_smul]
    · rw [if_neg h, if_neg h, m_zero_smul]
  · exact gSum_ite_eq G M g₀ (f g₀)

private lemma gFieldSum_eq {k : FieldData} (G : FinGroup) (f : G.Carrier → k.Carrier) :
    gFieldSum k G f = gSum G (fieldAsKMod k) f :=
  fieldFinSum_eq_modFinSum k _

private lemma gFieldSum_congr {k : FieldData} (G : FinGroup) {f g : G.Carrier → k.Carrier}
    (h : ∀ x, f x = g x) : gFieldSum k G f = gFieldSum k G g := by
  rw [gFieldSum_eq, gFieldSum_eq]; exact gSum_congr G (fieldAsKMod k) h

private lemma gFieldSum_add {k : FieldData} (G : FinGroup) (f g : G.Carrier → k.Carrier) :
    gFieldSum k G (fun x => k.add (f x) (g x)) = k.add (gFieldSum k G f) (gFieldSum k G g) := by
  rw [gFieldSum_eq, gFieldSum_eq, gFieldSum_eq]; exact gSum_add G (fieldAsKMod k) f g

private lemma gFieldSum_mul_left {k : FieldData} (G : FinGroup) (a : k.Carrier)
    (f : G.Carrier → k.Carrier) :
    gFieldSum k G (fun x => k.mul a (f x)) = k.mul a (gFieldSum k G f) := by
  rw [gFieldSum_eq, gFieldSum_eq]; exact gSum_smul G (fieldAsKMod k) a f

private lemma gFieldSum_mul_right {k : FieldData} (G : FinGroup) (a : k.Carrier)
    (f : G.Carrier → k.Carrier) :
    gFieldSum k G (fun x => k.mul (f x) a) = k.mul (gFieldSum k G f) a := by
  trans gFieldSum k G (fun x => k.mul a (f x))
  · exact gFieldSum_congr G (fun x => k.mul_comm (f x) a)
  · rw [gFieldSum_mul_left, k.mul_comm]

private lemma gFieldSum_comm {k : FieldData} (G H : FinGroup) (f : G.Carrier → H.Carrier → k.Carrier) :
    gFieldSum k G (fun g => gFieldSum k H (fun h => f g h)) =
      gFieldSum k H (fun h => gFieldSum k G (fun g => f g h)) := by
  let f' : G.Carrier → H.Carrier → (fieldAsKMod k).Carrier := f
  rw [gFieldSum_eq G, gFieldSum_eq H]
  trans gSum G (fieldAsKMod k) (fun g => gSum H (fieldAsKMod k) (fun h => f' g h))
  · exact gSum_congr G (fieldAsKMod k) (fun g => gFieldSum_eq H (fun h => f g h))
  · rw [gSum_comm G H (fieldAsKMod k) f']
    exact gSum_congr H (fieldAsKMod k) (fun h => (gFieldSum_eq G (fun g => f g h)).symm)

private lemma gFieldSum_trans_left {k : FieldData} (G : FinGroup) (g₀ : G.Carrier)
    (f : G.Carrier → k.Carrier) :
    gFieldSum k G (fun g => f (G.mul g₀ g)) = gFieldSum k G f := by
  rw [gFieldSum_eq, gFieldSum_eq]; exact gSum_mul_left G (fieldAsKMod k) g₀ f

private def finProdEquiv (a b : Nat) : (Fin a × Fin b) ≃ Fin (a * b) where
  toFun := fun p => ⟨p.1.val * b + p.2.val, by
    have h1 : p.1.val + 1 ≤ a := p.1.isLt
    have h2 : p.2.val < b := p.2.isLt
    have h3 : (p.1.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b h1
    rw [Nat.add_mul, Nat.one_mul] at h3
    omega⟩
  invFun := fun i =>
    have hb : 0 < b := by
      cases b with
      | zero => simp at i; exact Fin.elim0 i
      | succ b' => exact Nat.succ_pos b'
    (⟨i.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm a b ▸ i.isLt)⟩,
     ⟨i.val % b, Nat.mod_lt i.val hb⟩)
  left_inv := by
    intro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le y) hy
    apply Prod.ext <;> apply Fin.ext
    · change (x * b + y) / b = x
      rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt hy, Nat.add_zero]
    · change (x * b + y) % b = y
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
  right_inv := by
    intro ⟨i, hi⟩
    have hb : 0 < b := by
      cases b with
      | zero => simp at hi
      | succ b' => exact Nat.succ_pos b'
    apply Fin.ext
    change i / b * b + i % b = i
    rw [Nat.mul_comm, Nat.div_add_mod]

private lemma modFinSum_add_nat {k : FieldData} (M : KMod k) :
    ∀ {a b : Nat} (f : Fin (a + b) → M.Carrier),
      modFinSum M f =
        M.add (modFinSum M (fun i : Fin a => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩))
          (modFinSum M (fun j : Fin b => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩))
  | _, 0, f => by
      simp only [modFinSum, m_add_zero]
      rfl
  | a, b + 1, f => by
      change M.add (modFinSum M (fun i : Fin (a + b) => f i.castSucc)) (f (Fin.last (a + b))) = _
      rw [modFinSum_add_nat M (a := a) (b := b) (fun i => f i.castSucc), M.add_assoc]
      rfl

private lemma modFinSum_cast {k : FieldData} (M : KMod k) {m n : Nat} (h : m = n)
    (f : Fin m → M.Carrier) :
    modFinSum M f = modFinSum M (fun i : Fin n => f ⟨i.val, h.symm ▸ i.isLt⟩) := by
  subst h; rfl

private lemma modFinSum_finProd {k : FieldData} (M : KMod k) :
    ∀ {a b : Nat} (f : Fin (a * b) → M.Carrier),
      modFinSum M f =
        modFinSum M (fun i : Fin a => modFinSum M (fun j : Fin b => f (finProdEquiv a b (i, j))))
  | 0, b, f => by
      rw [modFinSum_cast M (Nat.zero_mul b)]; rfl
  | a + 1, b, f => by
      have hmul : (a + 1) * b = a * b + b := Nat.succ_mul a b
      rw [modFinSum_cast M hmul, modFinSum_add_nat M]
      simp only [modFinSum]
      congr 1
      · rw [modFinSum_finProd M (a := a) (b := b)]
        rfl

private def prodEquiv {α β γ δ : Type} (e1 : α ≃ γ) (e2 : β ≃ δ) : (α × β) ≃ (γ × δ) where
  toFun := fun p => (e1 p.1, e2 p.2)
  invFun := fun q => (e1.symm q.1, e2.symm q.2)
  left_inv := fun p => Prod.ext (e1.left_inv p.1) (e2.left_inv p.2)
  right_inv := fun q => Prod.ext (e1.right_inv q.1) (e2.right_inv q.2)

private def mkProdFinGroup (G H : FinGroup) : FinGroup where
  Carrier := G.Carrier × H.Carrier
  mul := fun p q => (G.mul p.1 q.1, H.mul p.2 q.2)
  one := (G.one, H.one)
  inv := fun p => (G.inv p.1, H.inv p.2)
  mul_assoc := fun _ _ _ => Prod.ext (G.mul_assoc _ _ _) (H.mul_assoc _ _ _)
  one_mul := fun _ => Prod.ext (G.one_mul _) (H.one_mul _)
  mul_one := fun _ => Prod.ext (G.mul_one _) (H.mul_one _)
  inv_mul_cancel := fun _ => Prod.ext (G.inv_mul_cancel _) (H.inv_mul_cancel _)
  mul_inv_cancel := fun _ => Prod.ext (G.mul_inv_cancel _) (H.mul_inv_cancel _)
  order := G.order * H.order
  equivFin := (prodEquiv G.equivFin H.equivFin).trans (finProdEquiv G.order H.order)

private def mkIsProdFinGroup (G H : FinGroup) : IsProdFinGroup G H (mkProdFinGroup G H) where
  equiv := Equiv.refl (G.Carrier × H.Carrier)
  map_one := rfl
  map_mul := fun _ _ => rfl
  map_inv := fun _ => rfl

private lemma gSum_prod {k : FieldData} (G H : FinGroup) (M : KMod k)
    (f : G.Carrier × H.Carrier → M.Carrier) :
    gSum (mkProdFinGroup G H) M f = gSum G M (fun g => gSum H M (fun h => f (g, h))) := by
  unfold gSum
  let gfn : Fin (G.order * H.order) → M.Carrier := fun i => f ((mkProdFinGroup G H).equivFin.symm i)
  change modFinSum M gfn = _
  rw [modFinSum_finProd M gfn]
  apply modFinSum_congr M
  intro i
  apply modFinSum_congr M
  intro j
  change f ((prodEquiv G.equivFin H.equivFin).symm ((finProdEquiv G.order H.order).symm
    (finProdEquiv G.order H.order (i, j)))) = f (G.equivFin.symm i, H.equivFin.symm j)
  rw [(finProdEquiv G.order H.order).symm_apply_apply]
  rfl

private lemma gFieldSum_prod {k : FieldData} (G H : FinGroup)
    (f : G.Carrier × H.Carrier → k.Carrier) :
    gFieldSum k (mkProdFinGroup G H) f =
      gFieldSum k G (fun g => gFieldSum k H (fun h => f (g, h))) := by
  let f' : G.Carrier × H.Carrier → (fieldAsKMod k).Carrier := f
  change gFieldSum k (mkProdFinGroup G H) f' = _
  rw [gFieldSum_eq (mkProdFinGroup G H) f', gSum_prod G H (fieldAsKMod k) f', gFieldSum_eq G]
  apply gSum_congr G (fieldAsKMod k)
  intro g
  exact (gFieldSum_eq H (fun h => f (g, h))).symm

/-! ## Section 3: Construction of dg-categories Ch^G, B_k G, B_k G ⊗_naive B_k H, DgMod(B) -/

private lemma gHomMap_ext {k : FieldData} {G : FinGroup} {X Y : GChainComplex k G} {n : Int}
    {f g : GHomMap X Y n} (h : ∀ i x, f.toFun i x = g.toFun i x) : f = g := by
  cases f; cases g
  congr
  funext i x
  exact h i x

private def gHomMod {k : FieldData} {G : FinGroup} (X Y : GChainComplex k G) (n : Int) : KMod k where
  Carrier := GHomMap X Y n
  zero :=
    { toFun := fun i _ => (Y.complex.mod (i + n)).zero
      map_add := fun i _ _ => ((Y.complex.mod (i + n)).zero_add _).symm
      map_smul := fun i a _ => (m_smul_zero (Y.complex.mod (i + n)) a).symm
      map_act := fun g i _ => (gact_zero Y g (i + n)).symm }
  add := fun f g =>
    { toFun := fun i x => (Y.complex.mod (i + n)).add (f.toFun i x) (g.toFun i x)
      map_add := fun i x y => by rw [f.map_add, g.map_add, m_add_comm4]
      map_smul := fun i a x => by rw [f.map_smul, g.map_smul, (Y.complex.mod (i + n)).smul_add]
      map_act := fun gr i x => by rw [f.map_act, g.map_act, Y.act_add] }
  neg := fun f =>
    { toFun := fun i x => (Y.complex.mod (i + n)).neg (f.toFun i x)
      map_add := fun i x y => by rw [f.map_add, m_neg_add]
      map_smul := fun i a x => by rw [f.map_smul, m_smul_neg]
      map_act := fun gr i x => by rw [f.map_act, gact_neg] }
  smul := fun a f =>
    { toFun := fun i x => (Y.complex.mod (i + n)).smul a (f.toFun i x)
      map_add := fun i x y => by rw [f.map_add, (Y.complex.mod (i + n)).smul_add]
      map_smul := fun i b x => by
        rw [f.map_smul, ← (Y.complex.mod (i + n)).mul_smul, k.mul_comm a b,
          (Y.complex.mod (i + n)).mul_smul]
      map_act := fun gr i x => by rw [f.map_act, Y.act_smul] }
  add_assoc := fun f g h => gHomMap_ext (fun i x => (Y.complex.mod (i + n)).add_assoc _ _ _)
  add_comm := fun f g => gHomMap_ext (fun i x => (Y.complex.mod (i + n)).add_comm _ _)
  zero_add := fun f => gHomMap_ext (fun i x => (Y.complex.mod (i + n)).zero_add _)
  add_left_neg := fun f => gHomMap_ext (fun i x => (Y.complex.mod (i + n)).add_left_neg _)
  smul_add := fun a f g => gHomMap_ext (fun i x => (Y.complex.mod (i + n)).smul_add _ _ _)
  add_smul := fun a b f => gHomMap_ext (fun i x => (Y.complex.mod (i + n)).add_smul _ _ _)
  mul_smul := fun a b f => gHomMap_ext (fun i x => (Y.complex.mod (i + n)).mul_smul _ _ _)
  one_smul := fun f => gHomMap_ext (fun i x => (Y.complex.mod (i + n)).one_smul _)

private def gHomDiff {k : FieldData} {G : FinGroup} (X Y : GChainComplex k G)
    (n : Int) (f : GHomMap X Y n) : GHomMap X Y (n + 1) where
  toFun := fun i x =>
    (Y.complex.mod (i + (n + 1))).add
      (shift (C := fun d => (Y.complex.mod d).Carrier) (Int.add_assoc i n 1)
        (Y.complex.d (i + n) (f.toFun i x)))
      ((Y.complex.mod (i + (n + 1))).neg
        (signAct (Y.complex.mod (i + (n + 1))) n
          (shift (C := fun d => (Y.complex.mod d).Carrier) (Int.add_right_comm i 1 n ▸ Int.add_assoc i n 1)
            (f.toFun (i + 1) (X.complex.d i x)))))
  map_add := fun i x y => by
    rw [f.map_add, Y.complex.d_add, shift_add, X.complex.d_add, f.map_add,
      shift_add, signAct_add, m_neg_add, m_add_comm4]
  map_smul := fun i a x => by
    rw [f.map_smul, Y.complex.d_smul, shift_smul, X.complex.d_smul, f.map_smul,
      shift_smul, signAct_smul, ← m_smul_neg, ← (Y.complex.mod (i + (n + 1))).smul_add]
  map_act := fun gr i x => by
    rw [f.map_act, ← Y.act_d, shift_gact, ← X.act_d, f.map_act, shift_gact, ← gact_signAct, ← gact_neg, ← Y.act_add]

private lemma gHomDiff_sq {k : FieldData} {G : FinGroup} (X Y : GChainComplex k G)
    (n : Int) (f : GHomMap X Y n) :
    gHomDiff X Y (n + 1) (gHomDiff X Y n f) = (gHomMod X Y (n + 1 + 1)).zero := by
  apply gHomMap_ext
  intro i x
  change (Y.complex.mod (i + (n + 1 + 1))).add _ _ = (Y.complex.mod (i + (n + 1 + 1))).zero
  simp only [gHomDiff]
  rw [Y.complex.d_add, shift_add, d_neg, shift_neg, signAct_d, shift_signAct,
    shift_add, signAct_add, m_neg_add, shift_neg, shift_signAct, signAct_neg, signAct_succ, m_neg_neg, m_neg_neg]
  have h1 : shift (C := fun d => (Y.complex.mod d).Carrier) (Int.add_assoc i (n + 1) 1)
      (Y.complex.d (i + (n + 1))
        (shift (C := fun d => (Y.complex.mod d).Carrier) (Int.add_assoc i n 1)
          (Y.complex.d (i + n) (f.toFun i x)))) = (Y.complex.mod (i + (n + 1 + 1))).zero := by
    rw [← shift_d Y.complex (Int.add_assoc i n 1), shift_trans, Y.complex.d_sq, shift_zero]
  have h2 : shift (C := fun d => (Y.complex.mod d).Carrier)
      (Int.add_right_comm i 1 (n + 1) ▸ Int.add_assoc i (n + 1) 1)
      (shift (C := fun d => (Y.complex.mod d).Carrier)
        (Int.add_right_comm (i + 1) 1 n ▸ Int.add_assoc (i + 1) n 1)
        (f.toFun (i + 1 + 1) (X.complex.d (i + 1) (X.complex.d i x)))) =
      (Y.complex.mod (i + (n + 1 + 1))).zero := by
    rw [X.complex.d_sq, gHom_zero, shift_zero, shift_zero]
  rw [h1, (Y.complex.mod _).zero_add, h2, signAct_zero, signAct_zero, m_add_zero]
  have hmid :
      shift (C := fun d => (Y.complex.mod d).Carrier) (Int.add_assoc i (n + 1) 1)
        (Y.complex.d (i + (n + 1))
          (shift (C := fun d => (Y.complex.mod d).Carrier)
            (Int.add_right_comm i 1 n ▸ Int.add_assoc i n 1)
            (f.toFun (i + 1) (X.complex.d i x)))) =
      shift (C := fun d => (Y.complex.mod d).Carrier)
        (Int.add_right_comm i 1 (n + 1) ▸ Int.add_assoc i (n + 1) 1)
        (shift (C := fun d => (Y.complex.mod d).Carrier) (Int.add_assoc (i + 1) n 1)
          (Y.complex.d (i + 1 + n) (f.toFun (i + 1) (X.complex.d i x)))) := by
    rw [← shift_d Y.complex (Int.add_right_comm i 1 n ▸ Int.add_assoc i n 1), shift_trans, shift_trans]
  rw [hmid, (Y.complex.mod _).add_left_neg]

private def gHomComplex {k : FieldData} {G : FinGroup} (X Y : GChainComplex k G) :
    ChainComplex k where
  mod := gHomMod X Y
  d := gHomDiff X Y
  d_add := fun n f g => gHomMap_ext (fun i x => by
    simp only [gHomDiff, gHomMod]
    rw [Y.complex.d_add, shift_add, shift_add, signAct_add, m_neg_add, m_add_comm4])
  d_smul := fun n a f => gHomMap_ext (fun i x => by
    simp only [gHomDiff, gHomMod]
    rw [Y.complex.d_smul, shift_smul, shift_smul, signAct_smul, ← m_smul_neg, ← (Y.complex.mod _).smul_add])
  d_sq := gHomDiff_sq X Y

private def mkChG (k : FieldData) (G : FinGroup) : DgCategory.{1} k where
  Obj := GChainComplex k G
  Hom := gHomComplex
  id := fun X =>
    { toFun := fun i x => shift (C := fun d => (X.complex.mod d).Carrier) (Int.add_zero i).symm x
      map_add := fun i x y => shift_add X.complex.mod _ x y
      map_smul := fun i a x => shift_smul X.complex.mod _ a x
      map_act := fun g i x => shift_gact X g _ x }
  comp := fun {X Y Z} m n f g =>
    { toFun := fun i x =>
        shift (C := fun d => (Z.complex.mod d).Carrier)
          (by omega : (i + n) + m = i + (m + n))
          (f.toFun (i + n) (g.toFun i x))
      map_add := fun i x y => by rw [g.map_add, f.map_add, shift_add]
      map_smul := fun i a x => by rw [g.map_smul, f.map_smul, shift_smul]
      map_act := fun gr i x => by rw [g.map_act, f.map_act, shift_gact] }
  comp_add_left := fun {_ _ Z} m n f₁ f₂ g => gHomMap_ext (fun i x => shift_add Z.complex.mod _ _ _)
  comp_add_right := fun {_ _ Z} m n f g₁ g₂ => gHomMap_ext (fun i x => by
    dsimp only [gHomComplex, gHomMod] at f g₁ g₂ ⊢
    rw [f.map_add, shift_add])
  comp_smul_left := fun {_ _ Z} m n a f g => gHomMap_ext (fun i x => shift_smul Z.complex.mod _ _ _)
  comp_smul_right := fun {_ _ Z} m n a f g => gHomMap_ext (fun i x => by
    dsimp only [gHomComplex, gHomMod] at f g ⊢
    rw [f.map_smul, shift_smul])
  id_comp := fun {X Y} n f => gHomMap_ext (fun i x => by
    dsimp only [gHomComplex, gHomMod] at f ⊢
    have hshift : ∀ {a b : Int} (h : a = b) (u : GHomMap X Y a),
        (shift (C := fun d => GHomMap X Y d) h u).toFun i x =
          shift (C := fun d => (Y.complex.mod d).Carrier) (congrArg (i + ·) h) (u.toFun i x) := by
      intro a b h u; subst h; rfl
    rw [hshift]; dsimp only
    rw [shift_trans, shift_trans]; rfl)
  comp_id := fun {X Y} n f => gHomMap_ext (fun i x => by
    dsimp only [gHomComplex, gHomMod] at f ⊢
    have hshift : ∀ {a b : Int} (h : a = b) (u : GHomMap X Y a),
        (shift (C := fun d => GHomMap X Y d) h u).toFun i x =
          shift (C := fun d => (Y.complex.mod d).Carrier) (congrArg (i + ·) h) (u.toFun i x) := by
      intro a b h u; subst h; rfl
    rw [hshift]; dsimp only
    rw [← gHom_shift f (Int.add_zero i).symm x, shift_trans, shift_trans]; rfl)
  comp_assoc := fun {W X Y Z} m n r f g h => gHomMap_ext (fun i x => by
    dsimp only [gHomComplex, gHomMod] at f g h ⊢
    have hshift : ∀ {a b : Int} (heq : a = b) (u : GHomMap W Z a),
        (shift (C := fun d => GHomMap W Z d) heq u).toFun i x =
          shift (C := fun d => (Z.complex.mod d).Carrier) (congrArg (i + ·) heq) (u.toFun i x) := by
      intro a b heq u; subst heq; rfl
    rw [hshift]; dsimp only
    rw [← gHom_shift f (by omega : (i + r) + n = i + (n + r)), shift_trans, shift_trans, shift_trans])
  d_id := fun X => gHomMap_ext (fun i x => by
    change (X.complex.mod (i + (0 + 1))).add _ _ = (X.complex.mod (i + (0 + 1))).zero
    rw [signAct_zero_int, ← shift_d X.complex (Int.add_zero i).symm, shift_trans, shift_trans]
    exact m_add_right_neg (X.complex.mod (i + (0 + 1))) _)
  leibniz := fun {X Y Z} m n f g => gHomMap_ext (fun i x => by
    have hshift : ∀ {a b : Int} (heq : a = b) (u : GHomMap X Z a),
        (shift (C := fun d => GHomMap X Z d) heq u).toFun i x =
          shift (C := fun d => (Z.complex.mod d).Carrier) (congrArg (i + ·) heq) (u.toFun i x) := by
      intro a b heq u; subst heq; rfl
    have hsign : ∀ {a : Int} (r : Int) (u : GHomMap X Z a),
        (signAct ((gHomComplex X Z).mod a) r u).toFun i x = signAct (Z.complex.mod (i + a)) r (u.toFun i x) := by
      intro a r u; rcases dec_em (r % 2 = 0) with h | h <;> simp [signAct, h, gHomComplex, gHomMod]
    change (gHomDiff X Z (m + n) _).toFun i x =
      (Z.complex.mod (i + (m + n + 1))).add
        ((shift (C := fun d => GHomMap X Z d) _ _).toFun i x)
        ((signAct ((gHomComplex X Z).mod (m + n + 1)) m
          (shift (C := fun d => GHomMap X Z d) _ _)).toFun i x)
    rw [hsign, hshift, hshift]; dsimp only [gHomComplex, gHomMod] at f g ⊢
    simp only [gHomDiff]
    rw [shift_add, shift_add, shift_neg, shift_signAct, f.map_add, shift_add, shift_add]
    -- Expand cleanly on both sides
    have hL1 :
        shift (C := fun d => (Z.complex.mod d).Carrier) (Int.add_assoc i (m + n) 1)
          (Z.complex.d (i + (m + n))
            (shift (C := fun d => (Z.complex.mod d).Carrier) (by omega : i + n + m = i + (m + n))
              (f.toFun (i + n) (g.toFun i x)))) =
        shift (C := fun d => (Z.complex.mod d).Carrier) (congrArg (i + ·) (Int.add_right_comm m 1 n))
          (shift (C := fun d => (Z.complex.mod d).Carrier) (by omega : i + n + (m + 1) = i + (m + 1 + n))
            (shift (C := fun d => (Z.complex.mod d).Carrier) (Int.add_assoc (i + n) m 1)
              (Z.complex.d (i + n + m) (f.toFun (i + n) (g.toFun i x))))) := by
      rw [← shift_d Z.complex (by omega : i + n + m = i + (m + n)), shift_trans, shift_trans, shift_trans]
    have hC :
        shift (C := fun d => (Z.complex.mod d).Carrier) (congrArg (i + ·) (Int.add_right_comm m 1 n))
          (shift (C := fun d => (Z.complex.mod d).Carrier) (by omega : i + n + (m + 1) = i + (m + 1 + n))
            (shift (C := fun d => (Z.complex.mod d).Carrier)
              (Int.add_right_comm (i + n) 1 m ▸ Int.add_assoc (i + n) m 1)
              (f.toFun (i + n + 1) (Y.complex.d (i + n) (g.toFun i x))))) =
        shift (C := fun d => (Z.complex.mod d).Carrier) (congrArg (i + ·) (Int.add_assoc m n 1).symm)
          (shift (C := fun d => (Z.complex.mod d).Carrier) (by omega : i + (n + 1) + m = i + (m + (n + 1)))
            (f.toFun (i + (n + 1))
              (shift (C := fun d => (Y.complex.mod d).Carrier) (Int.add_assoc i n 1)
                (Y.complex.d (i + n) (g.toFun i x))))) := by
      rw [← gHom_shift f (Int.add_assoc i n 1), shift_trans, shift_trans, shift_trans, shift_trans]
    have hR2 :
        shift (C := fun d => (Z.complex.mod d).Carrier) (Int.add_right_comm i 1 (m + n) ▸ Int.add_assoc i (m + n) 1)
          (shift (C := fun d => (Z.complex.mod d).Carrier) (by omega : i + 1 + n + m = i + 1 + (m + n))
            (f.toFun (i + 1 + n) (g.toFun (i + 1) (X.complex.d i x)))) =
        shift (C := fun d => (Z.complex.mod d).Carrier) (congrArg (i + ·) (Int.add_assoc m n 1).symm)
          (shift (C := fun d => (Z.complex.mod d).Carrier) (by omega : i + (n + 1) + m = i + (m + (n + 1)))
            (f.toFun (i + (n + 1))
              (shift (C := fun d => (Y.complex.mod d).Carrier)
                (Int.add_right_comm i 1 n ▸ Int.add_assoc i n 1)
                (g.toFun (i + 1) (X.complex.d i x))))) := by
      rw [← gHom_shift f (Int.add_right_comm i 1 n ▸ Int.add_assoc i n 1),
        shift_trans, shift_trans, shift_trans]
    rw [gHom_neg, gHom_signAct, shift_neg, shift_neg, shift_neg, shift_signAct, shift_signAct, shift_signAct,
      signAct_add, signAct_neg, ← signAct_add_int, ← hL1, ← hC, ← hR2]
    let M := Z.complex.mod (i + (m + n + 1))
    let A := shift (C := fun d => (Z.complex.mod d).Carrier) (Int.add_assoc i (m + n) 1)
      (Z.complex.d (i + (m + n))
        (shift (C := fun d => (Z.complex.mod d).Carrier) (by omega : i + n + m = i + (m + n))
          (f.toFun (i + n) (g.toFun i x))))
    let B := signAct M m
      (shift (C := fun d => (Z.complex.mod d).Carrier) (congrArg (i + ·) (Int.add_right_comm m 1 n))
        (shift (C := fun d => (Z.complex.mod d).Carrier) (by omega : i + n + (m + 1) = i + (m + 1 + n))
          (shift (C := fun d => (Z.complex.mod d).Carrier)
            (Int.add_right_comm (i + n) 1 m ▸ Int.add_assoc (i + n) m 1)
            (f.toFun (i + n + 1) (Y.complex.d (i + n) (g.toFun i x))))))
    let C := M.neg (signAct M (m + n)
      (shift (C := fun d => (Z.complex.mod d).Carrier)
        (Int.add_right_comm i 1 (m + n) ▸ Int.add_assoc i (m + n) 1)
        (shift (C := fun d => (Z.complex.mod d).Carrier) (by omega : i + 1 + n + m = i + 1 + (m + n))
          (f.toFun (i + 1 + n) (g.toFun (i + 1) (X.complex.d i x))))))
    change M.add A C = M.add (M.add A (M.neg B)) (M.add B C)
    rw [M.add_assoc, ← M.add_assoc (M.neg B) B C, M.add_left_neg, M.zero_add])

private def mkIsChG (k : FieldData) (G : FinGroup) : IsChG k G (mkChG k G) where
  objEquiv := Equiv.refl _
  homEquiv := fun _ _ _ => Equiv.refl _
  hom_add := fun _ _ _ _ _ _ _ => rfl
  hom_d := fun _ _ _ _ _ _ => rfl
  hom_id := fun _ _ _ => rfl
  hom_comp := fun _ _ _ _ _ _ _ _ _ => rfl

/-- Trivial `k`-module on `PUnit`. -/
private def punitKMod (k : FieldData) : KMod k where
  Carrier := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  smul := fun _ _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  add_left_neg := fun _ => rfl
  smul_add := fun _ _ _ => rfl
  add_smul := fun _ _ _ => rfl
  mul_smul := fun _ _ _ => rfl
  one_smul := fun _ => rfl

/-- Complex concentrated in degree `0` with `k`-module `M` and `d = 0`. -/
private def deg0Complex {k : FieldData} (M : KMod k) : ChainComplex k where
  mod := fun n => if n = 0 then M else punitKMod k
  d := fun n _ => (if n + 1 = 0 then M else punitKMod k).zero
  d_add := fun n _ _ => ((if n + 1 = 0 then M else punitKMod k).zero_add _).symm
  d_smul := fun n a _ => (m_smul_zero (if n + 1 = 0 then M else punitKMod k) a).symm
  d_sq := fun _ _ => rfl

/-- `k`-module structure on `G.Carrier → k.Carrier`. -/
private def gAlgMod (k : FieldData) (G : FinGroup) : KMod k where
  Carrier := G.Carrier → k.Carrier
  zero := fun _ => k.zero
  add := gAlgAdd k G
  neg := fun a g => k.neg (a g)
  smul := fun c a g => k.mul c (a g)
  add_assoc := fun _ _ _ => funext (fun _ => k.add_assoc _ _ _)
  add_comm := fun _ _ => funext (fun _ => k.add_comm _ _)
  zero_add := fun _ => funext (fun _ => k.zero_add _)
  add_left_neg := fun _ => funext (fun _ => k.add_left_neg _)
  smul_add := fun _ _ _ => funext (fun _ => k.left_distrib _ _ _)
  add_smul := fun _ _ _ => funext (fun _ => f_right_distrib k _ _ _)
  mul_smul := fun _ _ _ => funext (fun _ => k.mul_assoc _ _ _)
  one_smul := fun _ => funext (fun _ => k.one_mul _)

private lemma gAlgMul_add_left (k : FieldData) (G : FinGroup) (a₁ a₂ b : G.Carrier → k.Carrier) :
    gAlgMul k G (gAlgAdd k G a₁ a₂) b = gAlgAdd k G (gAlgMul k G a₁ b) (gAlgMul k G a₂ b) := by
  funext g
  unfold gAlgMul gAlgAdd
  rw [← gFieldSum_add]
  exact gFieldSum_congr G (fun x => f_right_distrib k _ _ _)

private lemma gAlgMul_add_right (k : FieldData) (G : FinGroup) (a b₁ b₂ : G.Carrier → k.Carrier) :
    gAlgMul k G a (gAlgAdd k G b₁ b₂) = gAlgAdd k G (gAlgMul k G a b₁) (gAlgMul k G a b₂) := by
  funext g
  unfold gAlgMul gAlgAdd
  rw [← gFieldSum_add]
  exact gFieldSum_congr G (fun x => k.left_distrib _ _ _)

private lemma gAlgMul_smul_left (k : FieldData) (G : FinGroup) (c : k.Carrier)
    (a b : G.Carrier → k.Carrier) :
    gAlgMul k G (fun g => k.mul c (a g)) b = fun g => k.mul c (gAlgMul k G a b g) := by
  funext g
  unfold gAlgMul
  rw [← gFieldSum_mul_left]
  exact gFieldSum_congr G (fun x => k.mul_assoc _ _ _)

private lemma gAlgMul_smul_right (k : FieldData) (G : FinGroup) (c : k.Carrier)
    (a b : G.Carrier → k.Carrier) :
    gAlgMul k G a (fun g => k.mul c (b g)) = fun g => k.mul c (gAlgMul k G a b g) := by
  funext g
  unfold gAlgMul
  rw [← gFieldSum_mul_left]
  exact gFieldSum_congr G (fun x => by rw [← k.mul_assoc, k.mul_comm (a x) c, k.mul_assoc])

private lemma gAlgMul_one_left (k : FieldData) (G : FinGroup) (a : G.Carrier → k.Carrier) :
    gAlgMul k G (deltaG k G G.one) a = a := by
  funext g
  unfold gAlgMul
  rw [gFieldSum_eq]
  have h : gSum G (fieldAsKMod k) (fun x => (fieldAsKMod k).smul (deltaG k G G.one x) (a (G.mul (G.inv x) g))) =
      a (G.mul (G.inv G.one) g) :=
    gSum_delta_smul G (fieldAsKMod k) G.one (fun x => a (G.mul (G.inv x) g))
  have hinv1 : G.inv G.one = G.one := by
    have h1 := G.mul_one (G.inv G.one)
    rw [G.inv_mul_cancel] at h1
    exact h1.symm
  rw [show gSum G (fieldAsKMod k) (fun x => k.mul (deltaG k G G.one x) (a (G.mul (G.inv x) g))) = a (G.mul (G.inv G.one) g) from h, hinv1, G.one_mul]

private lemma gAlgMul_one_right (k : FieldData) (G : FinGroup) (a : G.Carrier → k.Carrier) :
    gAlgMul k G a (deltaG k G G.one) = a := by
  funext g
  unfold gAlgMul
  rw [gFieldSum_eq]
  have h1 : ∀ x, k.mul (a x) (deltaG k G G.one (G.mul (G.inv x) g)) =
      (fieldAsKMod k).smul (deltaG k G g x) (a x) := by
    intro x
    change k.mul (a x) (deltaG k G G.one (G.mul (G.inv x) g)) = k.mul (deltaG k G g x) (a x)
    rw [k.mul_comm (a x)]
    congr 1
    unfold deltaG
    rcases dec_em (G.equivFin x = G.equivFin g) with hx | hx
    · have hxg : x = g := G.equivFin.injective hx
      subst hxg
      rw [G.inv_mul_cancel, if_pos rfl, if_pos rfl]
    · have hne : G.equivFin (G.mul (G.inv x) g) ≠ G.equivFin G.one := by
        intro heq
        have h2 : G.mul (G.inv x) g = G.one := G.equivFin.injective heq
        have h3 := congrArg (G.mul x) h2
        rw [← G.mul_assoc, G.mul_inv_cancel, G.one_mul, G.mul_one] at h3
        exact hx (congrArg G.equivFin h3.symm)
      rw [if_neg hne, if_neg hx]
  rw [gSum_congr G (fieldAsKMod k) h1]
  exact gSum_delta_smul G (fieldAsKMod k) g a

private lemma g_inv_mul (G : FinGroup) (x y : G.Carrier) :
    G.inv (G.mul x y) = G.mul (G.inv y) (G.inv x) := by
  have h : G.mul (G.mul x y) (G.mul (G.inv y) (G.inv x)) = G.one := by
    rw [G.mul_assoc, ← G.mul_assoc y (G.inv y) (G.inv x), G.mul_inv_cancel, G.one_mul, G.mul_inv_cancel]
  have h2 := congrArg (G.mul (G.inv (G.mul x y))) h
  rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul, G.mul_one] at h2
  exact h2.symm

private lemma gAlgMul_assoc (k : FieldData) (G : FinGroup) (a b c : G.Carrier → k.Carrier) :
    gAlgMul k G (gAlgMul k G a b) c = gAlgMul k G a (gAlgMul k G b c) := by
  funext g
  unfold gAlgMul
  trans gFieldSum k G (fun z => gFieldSum k G (fun x =>
      k.mul (k.mul (a x) (b (G.mul (G.inv x) z))) (c (G.mul (G.inv z) g))))
  · apply gFieldSum_congr G
    intro z
    exact (gFieldSum_mul_right G (c (G.mul (G.inv z) g)) _).symm
  · rw [gFieldSum_comm]
    apply gFieldSum_congr G
    intro x
    rw [← gFieldSum_mul_left G (a x)]
    rw [← gFieldSum_trans_left G x]
    apply gFieldSum_congr G
    intro y
    rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul, g_inv_mul, G.mul_assoc, k.mul_assoc]

private lemma deg0Complex_ne0_eq {k : FieldData} (M : KMod k) {n : Int} (hn : n ≠ 0) :
    ∀ (x y : ((deg0Complex M).mod n).Carrier), x = y := by
  have h : ((deg0Complex M).mod n).Carrier = PUnit := by simp [deg0Complex, hn, punitKMod]
  intro x y
  revert x y
  rw [h]
  intro x y; cases x; cases y; rfl

/-- Helper to build a one-object degree-0 dg-category from an associative `k`-algebra. -/
private def mkDeg0DgCat {k : FieldData} (Obj : Type) (M : KMod k)
    (one : M.Carrier) (mul : M.Carrier → M.Carrier → M.Carrier)
    (mul_add_left : ∀ a₁ a₂ b, mul (M.add a₁ a₂) b = M.add (mul a₁ b) (mul a₂ b))
    (mul_add_right : ∀ a b₁ b₂, mul a (M.add b₁ b₂) = M.add (mul a b₁) (mul a b₂))
    (mul_smul_left : ∀ c a b, mul (M.smul c a) b = M.smul c (mul a b))
    (mul_smul_right : ∀ c a b, mul a (M.smul c b) = M.smul c (mul a b))
    (one_mul : ∀ a, mul one a = a)
    (mul_one : ∀ a, mul a one = a)
    (mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)) :
    DgCategory.{0} k where
  Obj := Obj
  Hom := fun _ _ => deg0Complex M
  id := fun _ => one
  comp := fun {_ _ _} m n f g =>
    if hm : m = 0 then
      if hn : n = 0 then
        have hmn : m + n = 0 := by omega
        shift (C := fun d => ((deg0Complex M).mod d).Carrier) hmn.symm
          (mul (shift (C := fun d => ((deg0Complex M).mod d).Carrier) hm f)
               (shift (C := fun d => ((deg0Complex M).mod d).Carrier) hn g))
      else ((deg0Complex M).mod (m + n)).zero
    else ((deg0Complex M).mod (m + n)).zero
  comp_add_left := fun m n f₁ f₂ g => by
    rcases dec_em (m = 0) with hm | hm
    · rcases dec_em (n = 0) with hn | hn
      · subst hm; subst hn; exact mul_add_left f₁ f₂ g
      · simp [hm, hn, ((deg0Complex M).mod (m + n)).zero_add]
    · simp [hm, ((deg0Complex M).mod (m + n)).zero_add]
  comp_add_right := fun m n f g₁ g₂ => by
    rcases dec_em (m = 0) with hm | hm
    · rcases dec_em (n = 0) with hn | hn
      · subst hm; subst hn; exact mul_add_right f g₁ g₂
      · simp [hm, hn, ((deg0Complex M).mod (m + n)).zero_add]
    · simp [hm, ((deg0Complex M).mod (m + n)).zero_add]
  comp_smul_left := fun m n c f g => by
    rcases dec_em (m = 0) with hm | hm
    · rcases dec_em (n = 0) with hn | hn
      · subst hm; subst hn; exact mul_smul_left c f g
      · simp [hm, hn, m_smul_zero]
    · simp [hm, m_smul_zero]
  comp_smul_right := fun m n c f g => by
    rcases dec_em (m = 0) with hm | hm
    · rcases dec_em (n = 0) with hn | hn
      · subst hm; subst hn; exact mul_smul_right c f g
      · simp [hm, hn, m_smul_zero]
    · simp [hm, m_smul_zero]
  id_comp := fun n f => by
    rcases dec_em (n = 0) with hn | hn
    · subst hn; exact one_mul f
    · exact deg0Complex_ne0_eq M hn _ _
  comp_id := fun n f => by
    rcases dec_em (n = 0) with hn | hn
    · subst hn; exact mul_one f
    · exact deg0Complex_ne0_eq M hn _ _
  comp_assoc := fun m n r f g h => by
    have mul_zero_l : ∀ b, mul M.zero b = M.zero := fun b => by
      apply m_add_left_cancel M (x := mul M.zero b)
      rw [← mul_add_left, M.zero_add, m_add_zero]
    have mul_zero_r : ∀ a, mul a M.zero = M.zero := fun a => by
      apply m_add_left_cancel M (x := mul a M.zero)
      rw [← mul_add_right, M.zero_add, m_add_zero]
    rcases dec_em (m + (n + r) = 0) with hmnr | hmnr
    · rcases dec_em (m = 0) with hm | hm
      · rcases dec_em (n = 0) with hn | hn
        · have hr : r = 0 := by omega
          subst hm; subst hn; subst hr; exact mul_assoc f g h
        · subst hm
          have hmn : (0 : Int) + n ≠ 0 := by omega
          have hnr : n + r = 0 := by omega
          simp only [hn, hmn, hnr, dite_true, dite_false, shift_zero]
          have hzr : mul (shift (C := fun d => ((deg0Complex M).mod d).Carrier) (Eq.refl 0) f)
              ((deg0Complex M).mod 0).zero = ((deg0Complex M).mod 0).zero := mul_zero_r _
          rw [hzr]
          exact (shift_zero (deg0Complex M).mod _).symm
      · rcases dec_em (m + n = 0) with hmn | hmn
        · have hr : r = 0 := by omega
          subst hr
          simp only [hm, hmn, dite_true, dite_false, shift_zero]
          have hzl : mul ((deg0Complex M).mod 0).zero
              (shift (C := fun d => ((deg0Complex M).mod d).Carrier) (Eq.refl 0) h) =
              ((deg0Complex M).mod 0).zero := mul_zero_l _
          rw [hzl, shift_zero, shift_zero]
        · simp only [hm, hmn, dite_false, shift_zero]
    · exact deg0Complex_ne0_eq M hmnr _ _
  d_id := fun _ => rfl
  leibniz := fun m n f g => by
    have mul_zero_l : ∀ b, mul M.zero b = M.zero := fun b => by
      apply m_add_left_cancel M (x := mul M.zero b)
      rw [← mul_add_left, M.zero_add, m_add_zero]
    have mul_zero_r : ∀ a, mul a M.zero = M.zero := fun a => by
      apply m_add_left_cancel M (x := mul a M.zero)
      rw [← mul_add_right, M.zero_add, m_add_zero]
    rcases dec_em (m + n + 1 = 0) with h0 | h0
    · have hL : shift (C := fun d => ((deg0Complex M).mod d).Carrier) (Int.add_right_comm m 1 n)
          (if hm : m + 1 = 0 then
            if hn : n = 0 then
              shift (C := fun d => ((deg0Complex M).mod d).Carrier) (by omega : (m + 1) + n = 0).symm
                (mul (shift (C := fun d => ((deg0Complex M).mod d).Carrier) hm ((deg0Complex M).d m f))
                     (shift (C := fun d => ((deg0Complex M).mod d).Carrier) hn g))
            else ((deg0Complex M).mod ((m + 1) + n)).zero
          else ((deg0Complex M).mod ((m + 1) + n)).zero) = ((deg0Complex M).mod (m + n + 1)).zero := by
        rcases dec_em (m + 1 = 0) with hm | hm
        · rcases dec_em (n = 0) with hn | hn
          · subst hn
            simp only [hm, dite_true]
            have hd0 : shift (C := fun d => ((deg0Complex M).mod d).Carrier) hm ((deg0Complex M).d m f) =
                ((deg0Complex M).mod 0).zero := shift_zero (deg0Complex M).mod hm
            rw [hd0]
            have hzl : mul ((deg0Complex M).mod 0).zero
                (shift (C := fun d => ((deg0Complex M).mod d).Carrier) (Eq.refl 0) g) =
                ((deg0Complex M).mod 0).zero := mul_zero_l _
            rw [hzl, shift_zero, shift_zero]
          · simp [hm, hn, shift_zero]
        · simp [hm, shift_zero]
      have hR : shift (C := fun d => ((deg0Complex M).mod d).Carrier) (Int.add_assoc m n 1).symm
          (if hm : m = 0 then
            if hn : n + 1 = 0 then
              shift (C := fun d => ((deg0Complex M).mod d).Carrier) (by omega : m + (n + 1) = 0).symm
                (mul (shift (C := fun d => ((deg0Complex M).mod d).Carrier) hm f)
                     (shift (C := fun d => ((deg0Complex M).mod d).Carrier) hn ((deg0Complex M).d n g)))
            else ((deg0Complex M).mod (m + (n + 1))).zero
          else ((deg0Complex M).mod (m + (n + 1))).zero) = ((deg0Complex M).mod (m + n + 1)).zero := by
        rcases dec_em (m = 0) with hm | hm
        · rcases dec_em (n + 1 = 0) with hn | hn
          · subst hm
            simp only [hn, dite_true]
            have hd0 : shift (C := fun d => ((deg0Complex M).mod d).Carrier) hn ((deg0Complex M).d n g) =
                ((deg0Complex M).mod 0).zero := shift_zero (deg0Complex M).mod hn
            rw [hd0]
            have hzr : mul (shift (C := fun d => ((deg0Complex M).mod d).Carrier) (Eq.refl 0) f)
                ((deg0Complex M).mod 0).zero = ((deg0Complex M).mod 0).zero := mul_zero_r _
            rw [hzr, shift_zero, shift_zero]
          · simp [hm, hn, shift_zero]
        · simp [hm, shift_zero]
      change ((deg0Complex M).mod (m + n + 1)).zero = _
      rw [hL, hR, signAct_zero, ((deg0Complex M).mod (m + n + 1)).zero_add]
    · exact deg0Complex_ne0_eq M h0 _ _

private def mkBG (k : FieldData) (G : FinGroup) : DgCategory.{0} k :=
  mkDeg0DgCat PUnit (gAlgMod k G) (deltaG k G G.one) (gAlgMul k G)
    (gAlgMul_add_left k G) (gAlgMul_add_right k G)
    (gAlgMul_smul_left k G) (gAlgMul_smul_right k G)
    (gAlgMul_one_left k G) (gAlgMul_one_right k G)
    (gAlgMul_assoc k G)

private def mkIsBG (k : FieldData) (G : FinGroup) : IsBG k G (mkBG k G) where
  objEquiv := Equiv.refl PUnit
  hom0Equiv := Equiv.refl (G.Carrier → k.Carrier)
  hom_ne0 := fun n hn =>
    { toFun := fun x => by unfold mkBG mkDeg0DgCat deg0Complex at x; simp [hn] at x; exact x
      invFun := fun x => by unfold mkBG mkDeg0DgCat deg0Complex; simp [hn]; exact x
      left_inv := fun x => by unfold mkBG mkDeg0DgCat deg0Complex at x ⊢; simp [hn] at x ⊢
      right_inv := fun x => by cases x; rfl }
  hom0_add := fun _ _ => rfl
  hom0_id := rfl
  hom0_mul := fun _ _ => rfl

/-- `k`-module structure on `G.Carrier → H.Carrier → k.Carrier`. -/
private def tensorAlgMod (k : FieldData) (G H : FinGroup) : KMod k where
  Carrier := G.Carrier → H.Carrier → k.Carrier
  zero := fun _ _ => k.zero
  add := fun F₁ F₂ g h => k.add (F₁ g h) (F₂ g h)
  neg := fun F g h => k.neg (F g h)
  smul := fun c F g h => k.mul c (F g h)
  add_assoc := fun _ _ _ => funext (fun _ => funext (fun _ => k.add_assoc _ _ _))
  add_comm := fun _ _ => funext (fun _ => funext (fun _ => k.add_comm _ _))
  zero_add := fun _ => funext (fun _ => funext (fun _ => k.zero_add _))
  add_left_neg := fun _ => funext (fun _ => funext (fun _ => k.add_left_neg _))
  smul_add := fun _ _ _ => funext (fun _ => funext (fun _ => k.left_distrib _ _ _))
  add_smul := fun _ _ _ => funext (fun _ => funext (fun _ => f_right_distrib k _ _ _))
  mul_smul := fun _ _ _ => funext (fun _ => funext (fun _ => k.mul_assoc _ _ _))
  one_smul := fun _ => funext (fun _ => funext (fun _ => k.one_mul _))

private lemma uncurry_tensorAlgMul (k : FieldData) (G H : FinGroup)
    (F₁ F₂ : G.Carrier → H.Carrier → k.Carrier) (g : G.Carrier) (h : H.Carrier) :
    tensorAlgMul k G H F₁ F₂ g h =
      gAlgMul k (mkProdFinGroup G H) (fun p => F₁ p.1 p.2) (fun p => F₂ p.1 p.2) (g, h) := by
  unfold tensorAlgMul gAlgMul
  exact (gFieldSum_prod G H (fun p => k.mul (F₁ p.1 p.2) (F₂ (G.mul (G.inv p.1) g) (H.mul (H.inv p.2) h)))).symm

private lemma uncurry_pureTensor_one (k : FieldData) (G H : FinGroup) (p : G.Carrier × H.Carrier) :
    pureTensor k G H (deltaG k G G.one) (deltaG k H H.one) p.1 p.2 =
      deltaG k (mkProdFinGroup G H) (mkProdFinGroup G H).one p := by
  unfold pureTensor deltaG
  rcases dec_em (G.equivFin p.1 = G.equivFin G.one) with hg | hg
  · rcases dec_em (H.equivFin p.2 = H.equivFin H.one) with hh | hh
    · have hp1 : p.1 = G.one := G.equivFin.injective hg
      have hp2 : p.2 = H.one := H.equivFin.injective hh
      have hp : p = (G.one, H.one) := Prod.ext hp1 hp2
      have heq : (mkProdFinGroup G H).equivFin p = (mkProdFinGroup G H).equivFin (mkProdFinGroup G H).one := congrArg (mkProdFinGroup G H).equivFin hp
      rw [if_pos hg, if_pos hh, k.one_mul, if_pos heq]
    · have hne : (mkProdFinGroup G H).equivFin p ≠ (mkProdFinGroup G H).equivFin (mkProdFinGroup G H).one := by
        intro heq
        have hp : p = (G.one, H.one) := (mkProdFinGroup G H).equivFin.injective heq
        exact hh (congrArg (fun q : G.Carrier × H.Carrier => H.equivFin q.2) hp)
      rw [if_pos hg, if_neg hh, f_mul_zero, if_neg hne]
  · have hne : (mkProdFinGroup G H).equivFin p ≠ (mkProdFinGroup G H).equivFin (mkProdFinGroup G H).one := by
      intro heq
      have hp : p = (G.one, H.one) := (mkProdFinGroup G H).equivFin.injective heq
      exact hg (congrArg (fun q : G.Carrier × H.Carrier => G.equivFin q.1) hp)
    rw [if_neg hg, f_zero_mul, if_neg hne]

private def mkNaiveTensorBG (k : FieldData) (G H : FinGroup) : DgCategory.{0} k :=
  mkDeg0DgCat (PUnit × PUnit) (tensorAlgMod k G H)
    (pureTensor k G H (deltaG k G G.one) (deltaG k H H.one))
    (tensorAlgMul k G H)
    (fun F₁ F₂ F₃ => funext (fun g => funext (fun h => by
      dsimp only [tensorAlgMod] at F₁ F₂ F₃ ⊢
      rw [uncurry_tensorAlgMul, uncurry_tensorAlgMul, uncurry_tensorAlgMul]
      exact congrFun (gAlgMul_add_left k (mkProdFinGroup G H)
        (fun p => F₁ p.1 p.2) (fun p => F₂ p.1 p.2) (fun p => F₃ p.1 p.2)) (g, h))))
    (fun F₁ F₂ F₃ => funext (fun g => funext (fun h => by
      dsimp only [tensorAlgMod] at F₁ F₂ F₃ ⊢
      rw [uncurry_tensorAlgMul, uncurry_tensorAlgMul, uncurry_tensorAlgMul]
      exact congrFun (gAlgMul_add_right k (mkProdFinGroup G H)
        (fun p => F₁ p.1 p.2) (fun p => F₂ p.1 p.2) (fun p => F₃ p.1 p.2)) (g, h))))
    (fun c F₁ F₂ => funext (fun g => funext (fun h => by
      dsimp only [tensorAlgMod] at F₁ F₂ ⊢
      rw [uncurry_tensorAlgMul, uncurry_tensorAlgMul]
      exact congrFun (gAlgMul_smul_left k (mkProdFinGroup G H) c
        (fun p => F₁ p.1 p.2) (fun p => F₂ p.1 p.2)) (g, h))))
    (fun c F₁ F₂ => funext (fun g => funext (fun h => by
      dsimp only [tensorAlgMod] at F₁ F₂ ⊢
      rw [uncurry_tensorAlgMul, uncurry_tensorAlgMul]
      exact congrFun (gAlgMul_smul_right k (mkProdFinGroup G H) c
        (fun p => F₁ p.1 p.2) (fun p => F₂ p.1 p.2)) (g, h))))
    (fun F => funext (fun g => funext (fun h => by
      dsimp only [tensorAlgMod] at F ⊢
      rw [uncurry_tensorAlgMul]
      have h1 : (fun p : (mkProdFinGroup G H).Carrier =>
          pureTensor k G H (deltaG k G G.one) (deltaG k H H.one) p.1 p.2) =
          deltaG k (mkProdFinGroup G H) (mkProdFinGroup G H).one :=
        funext (uncurry_pureTensor_one k G H)
      rw [h1]
      exact congrFun (gAlgMul_one_left k (mkProdFinGroup G H) (fun p => F p.1 p.2)) (g, h))))
    (fun F => funext (fun g => funext (fun h => by
      dsimp only [tensorAlgMod] at F ⊢
      rw [uncurry_tensorAlgMul]
      have h1 : (fun p : (mkProdFinGroup G H).Carrier =>
          pureTensor k G H (deltaG k G G.one) (deltaG k H H.one) p.1 p.2) =
          deltaG k (mkProdFinGroup G H) (mkProdFinGroup G H).one :=
        funext (uncurry_pureTensor_one k G H)
      rw [h1]
      exact congrFun (gAlgMul_one_right k (mkProdFinGroup G H) (fun p => F p.1 p.2)) (g, h))))
    (fun F₁ F₂ F₃ => funext (fun g => funext (fun h => by
      dsimp only [tensorAlgMod] at F₁ F₂ F₃ ⊢
      rw [uncurry_tensorAlgMul, uncurry_tensorAlgMul]
      have hL : (fun p : (mkProdFinGroup G H).Carrier => tensorAlgMul k G H F₁ F₂ p.1 p.2) =
          gAlgMul k (mkProdFinGroup G H) (fun p => F₁ p.1 p.2) (fun p => F₂ p.1 p.2) :=
        funext (fun p => uncurry_tensorAlgMul k G H F₁ F₂ p.1 p.2)
      have hR : (fun p : (mkProdFinGroup G H).Carrier => tensorAlgMul k G H F₂ F₃ p.1 p.2) =
          gAlgMul k (mkProdFinGroup G H) (fun p => F₂ p.1 p.2) (fun p => F₃ p.1 p.2) :=
        funext (fun p => uncurry_tensorAlgMul k G H F₂ F₃ p.1 p.2)
      rw [hL, hR]
      exact congrFun (gAlgMul_assoc k (mkProdFinGroup G H)
        (fun p => F₁ p.1 p.2) (fun p => F₂ p.1 p.2) (fun p => F₃ p.1 p.2)) (g, h))))

private def mkIsNaiveTensorBG (k : FieldData) (G H : FinGroup) :
    IsNaiveTensorBG k G H (mkNaiveTensorBG k G H) where
  objEquiv := Equiv.refl (PUnit × PUnit)
  hom0Equiv := Equiv.refl (G.Carrier → H.Carrier → k.Carrier)
  hom_ne0 := fun n hn =>
    { toFun := fun x => by unfold mkNaiveTensorBG mkDeg0DgCat deg0Complex at x; simp [hn] at x; exact x
      invFun := fun x => by unfold mkNaiveTensorBG mkDeg0DgCat deg0Complex; simp [hn]; exact x
      left_inv := fun x => by unfold mkNaiveTensorBG mkDeg0DgCat deg0Complex at x ⊢; simp [hn] at x ⊢
      right_inv := fun x => by cases x; rfl }
  hom0_id := rfl
  hom0_mul := fun _ _ => rfl

/-- Construction of `DgMod(B)` for any small dg-category `B`. -/
private lemma dgModHom_ext {k : FieldData} {B : DgCategory.{0} k} {F G : DgModObj k B} {n : Int}
    {η ξ : DgModHom F G n} (h : ∀ b i x, η.toFun b i x = ξ.toFun b i x) : η = ξ := by
  cases η; cases ξ
  congr
  funext b i x
  exact h b i x

private def dgModHomMod {k : FieldData} {B : DgCategory.{0} k}
    (F G : DgModObj k B) (n : Int) : KMod k where
  Carrier := DgModHom F G n
  zero :=
    { toFun := fun b i _ => ((G.fiber b).mod (i + n)).zero
      map_add := fun b i _ _ => (((G.fiber b).mod (i + n)).zero_add _).symm
      map_smul := fun b i a _ => (m_smul_zero ((G.fiber b).mod (i + n)) a).symm
      map_act := fun m i f _ => by
        rw [dgMod_act_zero_right, shift_zero, signAct_zero] }
  add := fun η ξ =>
    { toFun := fun b i x => ((G.fiber b).mod (i + n)).add (η.toFun b i x) (ξ.toFun b i x)
      map_add := fun b i x y => by rw [η.map_add, ξ.map_add, m_add_comm4]
      map_smul := fun b i a x => by rw [η.map_smul, ξ.map_smul, ((G.fiber b).mod (i + n)).smul_add]
      map_act := fun m i f x => by
        rw [η.map_act, ξ.map_act, G.act_add_right, shift_add, signAct_add] }
  neg := fun η =>
    { toFun := fun b i x => ((G.fiber b).mod (i + n)).neg (η.toFun b i x)
      map_add := fun b i x y => by rw [η.map_add, m_neg_add]
      map_smul := fun b i a x => by rw [η.map_smul, m_smul_neg]
      map_act := fun m i f x => by
        rw [η.map_act, dgMod_act_neg_right, shift_neg, signAct_neg] }
  smul := fun a η =>
    { toFun := fun b i x => ((G.fiber b).mod (i + n)).smul a (η.toFun b i x)
      map_add := fun b i x y => by rw [η.map_add, ((G.fiber b).mod (i + n)).smul_add]
      map_smul := fun b i c x => by
        rw [η.map_smul, ← ((G.fiber b).mod (i + n)).mul_smul, k.mul_comm a c,
          ((G.fiber b).mod (i + n)).mul_smul]
      map_act := fun m i f x => by
        rw [η.map_act, G.act_smul_right, shift_smul, signAct_smul] }
  add_assoc := fun _ _ _ => dgModHom_ext (fun b i _ => ((G.fiber b).mod (i + n)).add_assoc _ _ _)
  add_comm := fun _ _ => dgModHom_ext (fun b i _ => ((G.fiber b).mod (i + n)).add_comm _ _)
  zero_add := fun _ => dgModHom_ext (fun b i _ => ((G.fiber b).mod (i + n)).zero_add _)
  add_left_neg := fun _ => dgModHom_ext (fun b i _ => ((G.fiber b).mod (i + n)).add_left_neg _)
  smul_add := fun _ _ _ => dgModHom_ext (fun b i _ => ((G.fiber b).mod (i + n)).smul_add _ _ _)
  add_smul := fun _ _ _ => dgModHom_ext (fun b i _ => ((G.fiber b).mod (i + n)).add_smul _ _ _)
  mul_smul := fun _ _ _ => dgModHom_ext (fun b i _ => ((G.fiber b).mod (i + n)).mul_smul _ _ _)
  one_smul := fun _ => dgModHom_ext (fun b i _ => ((G.fiber b).mod (i + n)).one_smul _)

private def dgModHomDiff {k : FieldData} {B : DgCategory.{0} k}
    (F G : DgModObj k B) (n : Int) (η : DgModHom F G n) : DgModHom F G (n + 1) where
  toFun := fun b i x =>
    ((G.fiber b).mod (i + (n + 1))).add
      (shift (C := fun d => ((G.fiber b).mod d).Carrier) (Int.add_assoc i n 1)
        ((G.fiber b).d (i + n) (η.toFun b i x)))
      (((G.fiber b).mod (i + (n + 1))).neg
        (signAct ((G.fiber b).mod (i + (n + 1))) n
          (shift (C := fun d => ((G.fiber b).mod d).Carrier)
            (Int.add_right_comm i 1 n ▸ Int.add_assoc i n 1)
            (η.toFun b (i + 1) ((F.fiber b).d i x)))))
  map_add := fun b i x y => by
    rw [η.map_add, (G.fiber b).d_add, shift_add, (F.fiber b).d_add, η.map_add,
      shift_add, signAct_add, m_neg_add, m_add_comm4]
  map_smul := fun b i a x => by
    rw [η.map_smul, (G.fiber b).d_smul, shift_smul, (F.fiber b).d_smul, η.map_smul,
      shift_smul, signAct_smul, ← m_smul_neg, ← ((G.fiber b).mod (i + (n + 1))).smul_add]
  map_act := fun {b₁ b₂} m i f x => by
    rw [η.map_act, signAct_d, shift_signAct, ← shift_d (G.fiber b₂) (by omega : m + (i + n) = m + i + n), G.act_add_right]
    -- Use explicit expansion of Leibniz on both F and G
    rw [G.act_leibniz, shift_add, shift_add, shift_signAct]
    rw [F.act_leibniz, η.map_add, shift_add, signAct_add, signAct_add, m_neg_add]
    rw [← dgModHom_shift η b₂ (Int.add_right_comm m 1 i), shift_trans, η.map_act]
    rw [dgModHom_signAct, ← dgModHom_shift η b₂ (Int.add_assoc m i 1).symm, shift_trans, η.map_act]
    rw [shift_signAct, shift_signAct, shift_signAct, shift_signAct, shift_trans, shift_trans]
    rw [dgMod_act_neg_right, dgMod_act_signAct_right, shift_add, shift_neg, shift_signAct,
      signAct_add, signAct_neg]
    -- Now check all 3 terms: df-terms cancel, and the remaining two match!
    rw [← signAct_add_int, ← signAct_add_int, ← signAct_add_int]
    have hdf :
        shift (C := fun d => ((G.fiber b₂).mod d).Carrier)
          (by omega : m + 1 + (i + n) = m + i + (n + 1))
          (G.act (m + 1) (i + n) ((B.Hom b₁ b₂).d m f) (η.toFun b₁ i x)) =
        shift (C := fun d => ((G.fiber b₂).mod d).Carrier)
          ((Int.add_right_comm (m + i) 1 n ▸ Int.add_assoc (m + i) n 1))
          (shift (C := fun d => ((G.fiber b₂).mod d).Carrier) (congrArg (· + n) (Int.add_right_comm m 1 i))
            (shift (C := fun d => ((G.fiber b₂).mod d).Carrier) (by omega : m + 1 + (i + n) = m + 1 + i + n)
              (G.act (m + 1) (i + n) ((B.Hom b₁ b₂).d m f) (η.toFun b₁ i x)))) := by
      rw [shift_trans, shift_trans]
    have hdg :
        shift (C := fun d => ((G.fiber b₂).mod d).Carrier)
          (by omega : m + (i + n + 1) = m + i + (n + 1))
          (G.act m (i + n + 1) f ((G.fiber b₁).d (i + n) (η.toFun b₁ i x))) =
        shift (C := fun d => ((G.fiber b₂).mod d).Carrier) (by omega : m + (i + (n + 1)) = m + i + (n + 1))
          (G.act m (i + (n + 1)) f
            (shift (C := fun d => ((G.fiber b₁).mod d).Carrier) (Int.add_assoc i n 1)
              ((G.fiber b₁).d (i + n) (η.toFun b₁ i x)))) := by
      rw [← dgMod_act_shift_right G m (Int.add_assoc i n 1), shift_trans]
    have hdf2 :
        shift (C := fun d => ((G.fiber b₂).mod d).Carrier)
          ((Int.add_right_comm (m + i) 1 n ▸ Int.add_assoc (m + i) n 1))
          (shift (C := fun d => ((G.fiber b₂).mod d).Carrier) (congrArg (· + n) (Int.add_assoc m i 1).symm)
            (shift (C := fun d => ((G.fiber b₂).mod d).Carrier) (by omega : m + (i + 1 + n) = m + (i + 1) + n)
              (G.act m (i + 1 + n) f (η.toFun b₁ (i + 1) ((F.fiber b₁).d i x))))) =
        shift (C := fun d => ((G.fiber b₂).mod d).Carrier) (by omega : m + (i + (n + 1)) = m + i + (n + 1))
          (G.act m (i + (n + 1)) f
            (shift (C := fun d => ((G.fiber b₁).mod d).Carrier)
              (Int.add_right_comm i 1 n ▸ Int.add_assoc i n 1)
              (η.toFun b₁ (i + 1) ((F.fiber b₁).d i x)))) := by
      rw [← dgMod_act_shift_right G m (Int.add_right_comm i 1 n ▸ Int.add_assoc i n 1),
        shift_trans, shift_trans, shift_trans]
    -- Match signs
    have hs1 : ∀ (x : ((G.fiber b₂).mod (m + i + (n + 1))).Carrier),
        signAct ((G.fiber b₂).mod (m + i + (n + 1))) (n + n * (m + 1)) x =
          signAct ((G.fiber b₂).mod (m + i + (n + 1))) (n * m) x := by
      intro u; unfold signAct
      have hev : (n + n * (m + 1)) % 2 = 0 ↔ (n * m) % 2 = 0 := by
        rw [Int.mul_add, Int.mul_one]; omega
      rcases dec_em ((n * m) % 2 = 0) with h | h
      · rw [if_pos (hev.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (hev.mp h')), if_neg h]
    have hs2 : ∀ (x : ((G.fiber b₂).mod (m + i + (n + 1))).Carrier),
        signAct ((G.fiber b₂).mod (m + i + (n + 1))) (n * m + m) x =
          signAct ((G.fiber b₂).mod (m + i + (n + 1))) ((n + 1) * m) x := by
      intro u; rw [Int.add_mul, Int.one_mul]
    have hs3 : ∀ (x : ((G.fiber b₂).mod (m + i + (n + 1))).Carrier),
        signAct ((G.fiber b₂).mod (m + i + (n + 1))) (n + m + n * m) x =
          signAct ((G.fiber b₂).mod (m + i + (n + 1))) ((n + 1) * m + n) x := by
      intro u; congr 1; rw [Int.add_mul, Int.one_mul]; omega
    rw [shift_signAct, shift_signAct, ← signAct_add_int, ← signAct_add_int,
      hs1, hs2, hs3, hdf, hdg, hdf2]
    let M := (G.fiber b₂).mod (m + i + (n + 1))
    let A := signAct M (n * m)
      (shift (C := fun d => ((G.fiber b₂).mod d).Carrier)
        ((Int.add_right_comm (m + i) 1 n ▸ Int.add_assoc (m + i) n 1))
        (shift (C := fun d => ((G.fiber b₂).mod d).Carrier) (congrArg (· + n) (Int.add_right_comm m 1 i))
          (shift (C := fun d => ((G.fiber b₂).mod d).Carrier) (by omega : m + 1 + (i + n) = m + 1 + i + n)
            (G.act (m + 1) (i + n) ((B.Hom b₁ b₂).d m f) (η.toFun b₁ i x)))))
    let B' := signAct M ((n + 1) * m)
      (shift (C := fun d => ((G.fiber b₂).mod d).Carrier) (by omega : m + (i + (n + 1)) = m + i + (n + 1))
        (G.act m (i + (n + 1)) f
          (shift (C := fun d => ((G.fiber b₁).mod d).Carrier) (Int.add_assoc i n 1)
            ((G.fiber b₁).d (i + n) (η.toFun b₁ i x)))))
    let C := M.neg (signAct M ((n + 1) * m + n)
      (shift (C := fun d => ((G.fiber b₂).mod d).Carrier) (by omega : m + (i + (n + 1)) = m + i + (n + 1))
        (G.act m (i + (n + 1)) f
          (shift (C := fun d => ((G.fiber b₁).mod d).Carrier)
            (Int.add_right_comm i 1 n ▸ Int.add_assoc i n 1)
            (η.toFun b₁ (i + 1) ((F.fiber b₁).d i x))))))
    change M.add (M.add A B') (M.add (M.neg A) C) = M.add B' C
    rw [m_add_comm4, m_add_right_neg, M.zero_add]

private lemma dgModHomDiff_sq {k : FieldData} {B : DgCategory.{0} k}
    (F G : DgModObj k B) (n : Int) (η : DgModHom F G n) :
    dgModHomDiff F G (n + 1) (dgModHomDiff F G n η) = (dgModHomMod F G (n + 1 + 1)).zero := by
  apply dgModHom_ext
  intro b i x
  change ((G.fiber b).mod (i + (n + 1 + 1))).add _ _ = ((G.fiber b).mod (i + (n + 1 + 1))).zero
  simp only [dgModHomDiff]
  rw [(G.fiber b).d_add, shift_add, d_neg, shift_neg, signAct_d, shift_signAct,
    shift_add, signAct_add, m_neg_add, shift_neg, shift_signAct, signAct_neg, signAct_succ, m_neg_neg, m_neg_neg]
  have h1 : shift (C := fun d => ((G.fiber b).mod d).Carrier) (Int.add_assoc i (n + 1) 1)
      ((G.fiber b).d (i + (n + 1))
        (shift (C := fun d => ((G.fiber b).mod d).Carrier) (Int.add_assoc i n 1)
          ((G.fiber b).d (i + n) (η.toFun b i x)))) = ((G.fiber b).mod (i + (n + 1 + 1))).zero := by
    rw [← shift_d (G.fiber b) (Int.add_assoc i n 1), shift_trans, (G.fiber b).d_sq, shift_zero]
  have h2 : shift (C := fun d => ((G.fiber b).mod d).Carrier)
      (Int.add_right_comm i 1 (n + 1) ▸ Int.add_assoc i (n + 1) 1)
      (shift (C := fun d => ((G.fiber b).mod d).Carrier)
        (Int.add_right_comm (i + 1) 1 n ▸ Int.add_assoc (i + 1) n 1)
        (η.toFun b (i + 1 + 1) ((F.fiber b).d (i + 1) ((F.fiber b).d i x)))) =
      ((G.fiber b).mod (i + (n + 1 + 1))).zero := by
    rw [(F.fiber b).d_sq, dgModHom_zero, shift_zero, shift_zero]
  rw [h1, ((G.fiber b).mod _).zero_add, h2, signAct_zero, signAct_zero, m_add_zero]
  have hmid :
      shift (C := fun d => ((G.fiber b).mod d).Carrier) (Int.add_assoc i (n + 1) 1)
        ((G.fiber b).d (i + (n + 1))
          (shift (C := fun d => ((G.fiber b).mod d).Carrier)
            (Int.add_right_comm i 1 n ▸ Int.add_assoc i n 1)
            (η.toFun b (i + 1) ((F.fiber b).d i x)))) =
      shift (C := fun d => ((G.fiber b).mod d).Carrier)
        (Int.add_right_comm i 1 (n + 1) ▸ Int.add_assoc i (n + 1) 1)
        (shift (C := fun d => ((G.fiber b).mod d).Carrier) (Int.add_assoc (i + 1) n 1)
          ((G.fiber b).d (i + 1 + n) (η.toFun b (i + 1) ((F.fiber b).d i x)))) := by
    rw [← shift_d (G.fiber b) (Int.add_right_comm i 1 n ▸ Int.add_assoc i n 1), shift_trans, shift_trans]
  rw [hmid, ((G.fiber b).mod _).add_left_neg]

private def dgModHomComplex {k : FieldData} {B : DgCategory.{0} k}
    (F G : DgModObj k B) : ChainComplex k where
  mod := dgModHomMod F G
  d := dgModHomDiff F G
  d_add := fun n η ξ => dgModHom_ext (fun b i x => by
    simp only [dgModHomDiff, dgModHomMod]
    rw [(G.fiber b).d_add, shift_add, shift_add, signAct_add, m_neg_add, m_add_comm4])
  d_smul := fun n a η => dgModHom_ext (fun b i x => by
    simp only [dgModHomDiff, dgModHomMod]
    rw [(G.fiber b).d_smul, shift_smul, shift_smul, signAct_smul, ← m_smul_neg, ← ((G.fiber b).mod _).smul_add])
  d_sq := dgModHomDiff_sq F G

private def mkDgMod (k : FieldData) (B : DgCategory.{0} k) : DgCategory.{1} k where
  Obj := DgModObj k B
  Hom := dgModHomComplex
  id := fun F =>
    { toFun := fun b i x => shift (C := fun d => ((F.fiber b).mod d).Carrier) (Int.add_zero i).symm x
      map_add := fun b i x y => shift_add (F.fiber b).mod _ x y
      map_smul := fun b i a x => shift_smul (F.fiber b).mod _ a x
      map_act := fun {b₁ b₂} m i f x => by
        rw [Int.zero_mul, signAct_zero_int, ← dgMod_act_shift_right F m (Int.add_zero i).symm, shift_trans] }
  comp := fun {F G H} m n η ξ =>
    { toFun := fun b i x =>
        shift (C := fun d => ((H.fiber b).mod d).Carrier)
          (by omega : (i + n) + m = i + (m + n))
          (η.toFun b (i + n) (ξ.toFun b i x))
      map_add := fun b i x y => by rw [ξ.map_add, η.map_add, shift_add]
      map_smul := fun b i a x => by rw [ξ.map_smul, η.map_smul, shift_smul]
      map_act := fun {b₁ b₂} r i f x => by
        dsimp only [dgModHomComplex, dgModHomMod] at η ξ ⊢
        rw [ξ.map_act, dgModHom_signAct, ← dgModHom_shift η b₂ (by omega : r + (i + n) = (r + i) + n),
          shift_signAct, shift_trans, η.map_act, shift_signAct, shift_trans,
          ← dgMod_act_shift_right H r (by omega : (i + n) + m = i + (m + n)), shift_trans,
          ← signAct_add_int, Int.add_mul, Int.add_comm (n * r) (m * r)] }
  comp_add_left := fun {_ _ H} m n η₁ η₂ ξ => dgModHom_ext (fun b i x => shift_add (H.fiber b).mod _ _ _)
  comp_add_right := fun {_ _ H} m n η ξ₁ ξ₂ => dgModHom_ext (fun b i x => by
    dsimp only [dgModHomComplex, dgModHomMod] at η ξ₁ ξ₂ ⊢
    rw [η.map_add, shift_add])
  comp_smul_left := fun {_ _ H} m n a η ξ => dgModHom_ext (fun b i x => shift_smul (H.fiber b).mod _ _ _)
  comp_smul_right := fun {_ _ H} m n a η ξ => dgModHom_ext (fun b i x => by
    dsimp only [dgModHomComplex, dgModHomMod] at η ξ ⊢
    rw [η.map_smul, shift_smul])
  id_comp := fun {F G} n η => dgModHom_ext (fun b i x => by
    dsimp only [dgModHomComplex, dgModHomMod] at η ⊢
    have hshift : ∀ {a c : Int} (h : a = c) (u : DgModHom F G a),
        (shift (C := fun d => DgModHom F G d) h u).toFun b i x =
          shift (C := fun d => ((G.fiber b).mod d).Carrier) (congrArg (i + ·) h) (u.toFun b i x) := by
      intro a c h u; subst h; rfl
    rw [hshift]; dsimp only
    rw [shift_trans, shift_trans]; rfl)
  comp_id := fun {F G} n η => dgModHom_ext (fun b i x => by
    dsimp only [dgModHomComplex, dgModHomMod] at η ⊢
    have hshift : ∀ {a c : Int} (h : a = c) (u : DgModHom F G a),
        (shift (C := fun d => DgModHom F G d) h u).toFun b i x =
          shift (C := fun d => ((G.fiber b).mod d).Carrier) (congrArg (i + ·) h) (u.toFun b i x) := by
      intro a c h u; subst h; rfl
    rw [hshift]; dsimp only
    rw [← dgModHom_shift η b (Int.add_zero i).symm x, shift_trans, shift_trans]; rfl)
  comp_assoc := fun {E F G H} m n r η ξ ζ => dgModHom_ext (fun b i x => by
    dsimp only [dgModHomComplex, dgModHomMod] at η ξ ζ ⊢
    have hshift : ∀ {a c : Int} (heq : a = c) (u : DgModHom E H a),
        (shift (C := fun d => DgModHom E H d) heq u).toFun b i x =
          shift (C := fun d => ((H.fiber b).mod d).Carrier) (congrArg (i + ·) heq) (u.toFun b i x) := by
      intro a c heq u; subst heq; rfl
    rw [hshift]; dsimp only
    rw [← dgModHom_shift η b (by omega : (i + r) + n = i + (n + r)), shift_trans, shift_trans, shift_trans])
  d_id := fun F => dgModHom_ext (fun b i x => by
    change ((F.fiber b).mod (i + (0 + 1))).add _ _ = ((F.fiber b).mod (i + (0 + 1))).zero
    rw [signAct_zero_int, ← shift_d (F.fiber b) (Int.add_zero i).symm, shift_trans, shift_trans]
    exact m_add_right_neg ((F.fiber b).mod (i + (0 + 1))) _)
  leibniz := fun {F G H} m n η ξ => dgModHom_ext (fun b i x => by
    have hshift : ∀ {a c : Int} (heq : a = c) (u : DgModHom F H a),
        (shift (C := fun d => DgModHom F H d) heq u).toFun b i x =
          shift (C := fun d => ((H.fiber b).mod d).Carrier) (congrArg (i + ·) heq) (u.toFun b i x) := by
      intro a c heq u; subst heq; rfl
    have hsign : ∀ {a : Int} (r : Int) (u : DgModHom F H a),
        (signAct ((dgModHomComplex F H).mod a) r u).toFun b i x =
          signAct ((H.fiber b).mod (i + a)) r (u.toFun b i x) := by
      intro a r u; rcases dec_em (r % 2 = 0) with h | h <;> simp [signAct, h, dgModHomComplex, dgModHomMod]
    change (dgModHomDiff F H (m + n) _).toFun b i x =
      ((H.fiber b).mod (i + (m + n + 1))).add
        ((shift (C := fun d => DgModHom F H d) _ _).toFun b i x)
        ((signAct ((dgModHomComplex F H).mod (m + n + 1)) m
          (shift (C := fun d => DgModHom F H d) _ _)).toFun b i x)
    rw [hsign, hshift, hshift]; dsimp only [dgModHomComplex, dgModHomMod] at η ξ ⊢
    simp only [dgModHomDiff]
    rw [shift_add, shift_add, shift_neg, shift_signAct, η.map_add, shift_add, shift_add]
    have hL1 :
        shift (C := fun d => ((H.fiber b).mod d).Carrier) (Int.add_assoc i (m + n) 1)
          ((H.fiber b).d (i + (m + n))
            (shift (C := fun d => ((H.fiber b).mod d).Carrier) (by omega : i + n + m = i + (m + n))
              (η.toFun b (i + n) (ξ.toFun b i x)))) =
        shift (C := fun d => ((H.fiber b).mod d).Carrier) (congrArg (i + ·) (Int.add_right_comm m 1 n))
          (shift (C := fun d => ((H.fiber b).mod d).Carrier) (by omega : i + n + (m + 1) = i + (m + 1 + n))
            (shift (C := fun d => ((H.fiber b).mod d).Carrier) (Int.add_assoc (i + n) m 1)
              ((H.fiber b).d (i + n + m) (η.toFun b (i + n) (ξ.toFun b i x))))) := by
      rw [← shift_d (H.fiber b) (by omega : i + n + m = i + (m + n)), shift_trans, shift_trans, shift_trans]
    have hC :
        shift (C := fun d => ((H.fiber b).mod d).Carrier) (congrArg (i + ·) (Int.add_right_comm m 1 n))
          (shift (C := fun d => ((H.fiber b).mod d).Carrier) (by omega : i + n + (m + 1) = i + (m + 1 + n))
            (shift (C := fun d => ((H.fiber b).mod d).Carrier)
              (Int.add_right_comm (i + n) 1 m ▸ Int.add_assoc (i + n) m 1)
              (η.toFun b (i + n + 1) ((G.fiber b).d (i + n) (ξ.toFun b i x))))) =
        shift (C := fun d => ((H.fiber b).mod d).Carrier) (congrArg (i + ·) (Int.add_assoc m n 1).symm)
          (shift (C := fun d => ((H.fiber b).mod d).Carrier) (by omega : i + (n + 1) + m = i + (m + (n + 1)))
            (η.toFun b (i + (n + 1))
              (shift (C := fun d => ((G.fiber b).mod d).Carrier) (Int.add_assoc i n 1)
                ((G.fiber b).d (i + n) (ξ.toFun b i x))))) := by
      rw [← dgModHom_shift η b (Int.add_assoc i n 1), shift_trans, shift_trans, shift_trans, shift_trans]
    have hR2 :
        shift (C := fun d => ((H.fiber b).mod d).Carrier) (Int.add_right_comm i 1 (m + n) ▸ Int.add_assoc i (m + n) 1)
          (shift (C := fun d => ((H.fiber b).mod d).Carrier) (by omega : i + 1 + n + m = i + 1 + (m + n))
            (η.toFun b (i + 1 + n) (ξ.toFun b (i + 1) ((F.fiber b).d i x)))) =
        shift (C := fun d => ((H.fiber b).mod d).Carrier) (congrArg (i + ·) (Int.add_assoc m n 1).symm)
          (shift (C := fun d => ((H.fiber b).mod d).Carrier) (by omega : i + (n + 1) + m = i + (m + (n + 1)))
            (η.toFun b (i + (n + 1))
              (shift (C := fun d => ((G.fiber b).mod d).Carrier)
                (Int.add_right_comm i 1 n ▸ Int.add_assoc i n 1)
                (ξ.toFun b (i + 1) ((F.fiber b).d i x))))) := by
      rw [← dgModHom_shift η b (Int.add_right_comm i 1 n ▸ Int.add_assoc i n 1),
        shift_trans, shift_trans, shift_trans]
    rw [dgModHom_neg, dgModHom_signAct, shift_neg, shift_neg, shift_neg, shift_signAct, shift_signAct, shift_signAct,
      signAct_add, signAct_neg, ← signAct_add_int, ← hL1, ← hC, ← hR2]
    let M := (H.fiber b).mod (i + (m + n + 1))
    let A := shift (C := fun d => ((H.fiber b).mod d).Carrier) (Int.add_assoc i (m + n) 1)
      ((H.fiber b).d (i + (m + n))
        (shift (C := fun d => ((H.fiber b).mod d).Carrier) (by omega : i + n + m = i + (m + n))
          (η.toFun b (i + n) (ξ.toFun b i x))))
    let B' := signAct M m
      (shift (C := fun d => ((H.fiber b).mod d).Carrier) (congrArg (i + ·) (Int.add_right_comm m 1 n))
        (shift (C := fun d => ((H.fiber b).mod d).Carrier) (by omega : i + n + (m + 1) = i + (m + 1 + n))
          (shift (C := fun d => ((H.fiber b).mod d).Carrier)
            (Int.add_right_comm (i + n) 1 m ▸ Int.add_assoc (i + n) m 1)
            (η.toFun b (i + n + 1) ((G.fiber b).d (i + n) (ξ.toFun b i x))))))
    let C := M.neg (signAct M (m + n)
      (shift (C := fun d => ((H.fiber b).mod d).Carrier)
        (Int.add_right_comm i 1 (m + n) ▸ Int.add_assoc i (m + n) 1)
        (shift (C := fun d => ((H.fiber b).mod d).Carrier) (by omega : i + 1 + n + m = i + 1 + (m + n))
          (η.toFun b (i + 1 + n) (ξ.toFun b (i + 1) ((F.fiber b).d i x))))))
    change M.add A C = M.add (M.add A (M.neg B')) (M.add B' C)
    rw [M.add_assoc, ← M.add_assoc (M.neg B') B' C, M.add_left_neg, M.zero_add])

private def mkIsDgMod (k : FieldData) (B : DgCategory.{0} k) : IsDgMod k B (mkDgMod k B) where
  objEquiv := Equiv.refl _
  homEquiv := fun _ _ _ => Equiv.refl _
  hom_id := fun _ _ _ _ => rfl
  hom_comp := fun _ _ _ _ _ _ _ _ _ _ => rfl

/-! ## Section 4: Canonical dg-category isomorphisms Φ_G, Ψ_{G,H}, Θ_{G,H} -/

private lemma dgModObj_ext_deg0 {k : FieldData} {B : DgCategory.{0} k}
    {F₁ F₂ : DgModObj k B}
    (hfiber : F₁.fiber = F₂.fiber)
    (hact : ∀ b₁ b₂ m n (f : ((B.Hom b₁ b₂).mod m).Carrier) (x : ((F₁.fiber b₁).mod n).Carrier),
      cast (by rw [hfiber]) (F₁.act m n f x) = F₂.act m n f (cast (by rw [hfiber]) x)) :
    F₁ = F₂ := by
  cases F₁; cases F₂
  dsimp at hfiber hact
  subst hfiber
  congr
  funext b₁ b₂ m n f x
  exact hact b₁ b₂ m n f x

private lemma gChainComplex_ext {k : FieldData} {G : FinGroup}
    {X Y : GChainComplex k G}
    (hcx : X.complex = Y.complex)
    (hact : ∀ g n (x : (X.complex.mod n).Carrier),
      cast (by rw [hcx]) (X.act g n x) = Y.act g n (cast (by rw [hcx]) x)) :
    X = Y := by
  cases X; cases Y
  dsimp at hcx hact
  subst hcx
  congr
  funext g n x
  exact hact g n x

private lemma gAlg_expand (k : FieldData) (G : FinGroup) (a : G.Carrier → k.Carrier) :
    a = gSum G (gAlgMod k G) (fun g => (gAlgMod k G).smul (a g) (deltaG k G g)) := by
  funext g₀
  have heval : ∀ (f : G.Carrier → (gAlgMod k G).Carrier),
      (gSum G (gAlgMod k G) f) g₀ = gFieldSum k G (fun g => f g g₀) := by
    intro f
    rw [gFieldSum_eq]
    exact gSum_map G (gAlgMod k G) (fieldAsKMod k) (fun u => u g₀) rfl (fun _ _ => rfl) f
  rw [heval, gFieldSum_eq]
  have h1 : ∀ g, k.mul (a g) (deltaG k G g g₀) = (fieldAsKMod k).smul (deltaG k G g₀ g) (a g) := by
    intro g
    change k.mul (a g) (deltaG k G g g₀) = k.mul (deltaG k G g₀ g) (a g)
    rw [k.mul_comm (a g)]
    congr 1
    unfold deltaG
    rcases dec_em (G.equivFin g₀ = G.equivFin g) with h | h
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  exact ((gSum_congr G (fieldAsKMod k) h1).trans (gSum_delta_smul G (fieldAsKMod k) g₀ a)).symm

private def chGToDgModObj (k : FieldData) (G : FinGroup) (X : GChainComplex k G) :
    DgModObj k (mkBG k G) where
  fiber := fun _ => X.complex
  act := fun {_ _} m n f x =>
    if hm : m = 0 then
      let a : G.Carrier → k.Carrier := shift (C := fun d => (((mkBG k G).Hom _ _).mod d).Carrier) hm f
      shift (C := fun d => (X.complex.mod d).Carrier) (by omega : n = m + n)
        (gSum G (X.complex.mod n) (fun g => (X.complex.mod n).smul (a g) (X.act g n x)))
    else (X.complex.mod (m + n)).zero
  act_add_left := fun m n f₁ f₂ x => by
    rcases dec_em (m = 0) with hm | hm
    · subst hm
      simp only [dite_true]
      rw [← shift_add X.complex.mod (Int.zero_add n).symm]
      congr 1
      rw [← gSum_add]
      exact gSum_congr G (X.complex.mod n) (fun g => (X.complex.mod n).add_smul _ _ _)
    · simp [hm, (X.complex.mod (m + n)).zero_add]
  act_add_right := fun m n f x₁ x₂ => by
    rcases dec_em (m = 0) with hm | hm
    · subst hm
      simp only [dite_true]
      rw [← shift_add X.complex.mod (Int.zero_add n).symm]
      congr 1
      rw [← gSum_add]
      exact gSum_congr G (X.complex.mod n) (fun g => by rw [X.act_add, (X.complex.mod n).smul_add])
    · simp [hm, (X.complex.mod (m + n)).zero_add]
  act_smul_left := fun m n c f x => by
    rcases dec_em (m = 0) with hm | hm
    · subst hm
      simp only [dite_true]
      rw [← shift_smul X.complex.mod (Int.zero_add n).symm]
      congr 1
      rw [← gSum_smul]
      exact gSum_congr G (X.complex.mod n) (fun g => (X.complex.mod n).mul_smul _ _ _)
    · simp [hm, m_smul_zero]
  act_smul_right := fun m n c f x => by
    rcases dec_em (m = 0) with hm | hm
    · subst hm
      simp only [dite_true]
      rw [← shift_smul X.complex.mod (Int.zero_add n).symm]
      congr 1
      rw [← gSum_smul]
      exact gSum_congr G (X.complex.mod n) (fun g => by
        rw [X.act_smul, ← (X.complex.mod n).mul_smul, k.mul_comm _ c, (X.complex.mod n).mul_smul])
    · simp [hm, m_smul_zero]
  act_id := fun n x => by
    simp only [dite_true]
    rw [shift_trans, shift_rfl]
    change gSum G (X.complex.mod n) (fun g => (X.complex.mod n).smul (deltaG k G G.one g) (X.act g n x)) = x
    rw [gSum_delta_smul G (X.complex.mod n) G.one (fun g => X.act g n x), X.act_one]
  act_comp := fun m n r f g x => by
    rcases dec_em (m = 0) with hm | hm
    · rcases dec_em (n = 0) with hn | hn
      · subst hm; subst hn
        have h00 : (0 : Int) + 0 = 0 := rfl
        simp only [h00, dite_true]
        rw [shift_trans]
        change shift (C := fun d => (X.complex.mod d).Carrier) (by omega : r = 0 + (0 + r))
            (gSum G (X.complex.mod r) (fun u =>
              (X.complex.mod r).smul (gAlgMul k G f g u) (X.act u r x))) =
          shift (C := fun d => (X.complex.mod d).Carrier) (Int.zero_add (0 + r)).symm
            (gSum G (X.complex.mod (0 + r)) (fun u =>
              (X.complex.mod (0 + r)).smul (f u)
                (X.act u (0 + r)
                  (shift (C := fun d => (X.complex.mod d).Carrier) (Int.zero_add r).symm
                    (gSum G (X.complex.mod r) (fun v => (X.complex.mod r).smul (g v) (X.act v r x)))))))
        have hact_sh : ∀ u,
            X.act u (0 + r)
              (shift (C := fun d => (X.complex.mod d).Carrier) (Int.zero_add r).symm
                (gSum G (X.complex.mod r) (fun v => (X.complex.mod r).smul (g v) (X.act v r x)))) =
            shift (C := fun d => (X.complex.mod d).Carrier) (Int.zero_add r).symm
              (X.act u r (gSum G (X.complex.mod r) (fun v => (X.complex.mod r).smul (g v) (X.act v r x)))) :=
          fun u => (shift_gact X u (Int.zero_add r).symm _).symm
        have hRHS :
            gSum G (X.complex.mod (0 + r)) (fun u =>
              (X.complex.mod (0 + r)).smul (f u)
                (X.act u (0 + r)
                  (shift (C := fun d => (X.complex.mod d).Carrier) (Int.zero_add r).symm
                    (gSum G (X.complex.mod r) (fun v => (X.complex.mod r).smul (g v) (X.act v r x)))))) =
            shift (C := fun d => (X.complex.mod d).Carrier) (Int.zero_add r).symm
              (gSum G (X.complex.mod r) (fun u =>
                (X.complex.mod r).smul (f u)
                  (X.act u r (gSum G (X.complex.mod r) (fun v => (X.complex.mod r).smul (g v) (X.act v r x)))))) := by
          trans gSum G (X.complex.mod (0 + r)) (fun u =>
              shift (C := fun d => (X.complex.mod d).Carrier) (Int.zero_add r).symm
                ((X.complex.mod r).smul (f u)
                  (X.act u r (gSum G (X.complex.mod r) (fun v => (X.complex.mod r).smul (g v) (X.act v r x))))))
          · apply gSum_congr G (X.complex.mod (0 + r))
            intro u
            rw [hact_sh u, shift_smul]
          · exact (gSum_map G (X.complex.mod r) (X.complex.mod (0 + r))
              (shift (C := fun d => (X.complex.mod d).Carrier) (Int.zero_add r).symm)
              (shift_zero _ _) (shift_add _ _) _).symm
        rw [hRHS, shift_trans]
        congr 1
        -- Now prove the double sum identity in `X.complex.mod r`
        trans gSum G (X.complex.mod r) (fun u =>
            gSum G (X.complex.mod r) (fun w =>
              (X.complex.mod r).smul (k.mul (f w) (g (G.mul (G.inv w) u))) (X.act u r x)))
        · apply gSum_congr G (X.complex.mod r)
          intro u
          unfold gAlgMul
          rw [gFieldSum_eq]
          exact gSum_map G (fieldAsKMod k) (X.complex.mod r)
            (fun c => (X.complex.mod r).smul c (X.act u r x))
            (m_zero_smul _ _) (fun _ _ => (X.complex.mod r).add_smul _ _ _) _
        · rw [gSum_comm]
          apply gSum_congr G (X.complex.mod r)
          intro w
          rw [gSum_map G (X.complex.mod r) (X.complex.mod r) (X.act w r) (gact_zero X w r) (X.act_add w r),
            ← gSum_smul, ← gSum_mul_left G (X.complex.mod r) w]
          apply gSum_congr G (X.complex.mod r)
          intro v
          rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul, X.act_smul,
            (X.complex.mod r).mul_smul, X.act_mul]
      · subst hm
        have hmn : (0 : Int) + n ≠ 0 := by omega
        simp only [hn, hmn, dite_false, dite_true, shift_zero]
        have hz : gSum G (X.complex.mod (n + r))
            (fun u => (X.complex.mod (n + r)).smul (f u) (X.act u (n + r) (X.complex.mod (n + r)).zero)) =
            (X.complex.mod (n + r)).zero := by
          trans gSum G (X.complex.mod (n + r)) (fun _ => (X.complex.mod (n + r)).zero)
          · exact gSum_congr G (X.complex.mod (n + r)) (fun u => by rw [gact_zero, m_smul_zero])
          · exact gSum_zero G (X.complex.mod (n + r))
        change (X.complex.mod (0 + (n + r))).zero =
          shift (C := fun d => (X.complex.mod d).Carrier) _
            (gSum G (X.complex.mod (n + r)) (fun u => (X.complex.mod (n + r)).smul (f u) (X.act u (n + r) (X.complex.mod (n + r)).zero)))
        rw [hz, shift_zero]
    · rcases dec_em (m + n = 0) with hmn | hmn
      · have hzero : (mkBG k G).comp m n f g = (((mkBG k G).Hom _ _).mod (m + n)).zero := by
          unfold mkBG mkDeg0DgCat; simp [hm]
        simp only [hm, hmn, dite_true, dite_false]
        rw [hzero, shift_zero]
        have hz : gSum G (X.complex.mod r)
            (fun u => (X.complex.mod r).smul (((gAlgMod k G).zero) u) (X.act u r x)) =
            (X.complex.mod r).zero := by
          trans gSum G (X.complex.mod r) (fun _ => (X.complex.mod r).zero)
          · exact gSum_congr G (X.complex.mod r) (fun u => m_zero_smul _ _)
          · exact gSum_zero G (X.complex.mod r)
        change shift (C := fun d => (X.complex.mod d).Carrier) _
          (shift (C := fun d => (X.complex.mod d).Carrier) _ (gSum G (X.complex.mod r)
            (fun u => (X.complex.mod r).smul ((gAlgMod k G).zero u) (X.act u r x)))) = _
        rw [hz, shift_zero, shift_zero]
      · simp [hm, hmn, shift_zero]
  act_leibniz := fun m n f x => by
    rcases dec_em (m = 0) with hm | hm
    · subst hm
      have h1 : (0 : Int) + 1 ≠ 0 := by omega
      simp only [dite_true, h1, dite_false, shift_zero, (X.complex.mod _).zero_add, signAct_zero_int]
      rw [← shift_d X.complex (Int.zero_add n).symm, shift_trans]
      congr 1
      rw [gSum_map G (X.complex.mod n) (X.complex.mod (n + 1)) (X.complex.d n)
        (d_zero X.complex n) (X.complex.d_add n)]
      exact gSum_congr G (X.complex.mod (n + 1)) (fun g => by rw [X.complex.d_smul, X.act_d])
    · have hd0 : ((mkBG k G).Hom _ _).d m f = (((mkBG k G).Hom _ _).mod (m + 1)).zero := rfl
      simp only [hm, dite_false, d_zero, shift_zero, signAct_zero, m_add_zero]
      rcases dec_em (m + 1 = 0) with hm1 | hm1
      · simp only [hm1, dite_true]
        rw [hd0, shift_zero]
        have hz : gSum G (X.complex.mod n)
            (fun u => (X.complex.mod n).smul ((gAlgMod k G).zero u) (X.act u n x)) =
            (X.complex.mod n).zero := by
          trans gSum G (X.complex.mod n) (fun _ => (X.complex.mod n).zero)
          · exact gSum_congr G (X.complex.mod n) (fun u => m_zero_smul _ _)
          · exact gSum_zero G (X.complex.mod n)
        change (X.complex.mod (m + n + 1)).zero =
          shift (C := fun d => (X.complex.mod d).Carrier) _
            (shift (C := fun d => (X.complex.mod d).Carrier) _
              (gSum G (X.complex.mod n) (fun u => (X.complex.mod n).smul ((gAlgMod k G).zero u) (X.act u n x))))
        rw [hz, shift_zero, shift_zero]
      · simp only [hm1, dite_false, shift_zero]

private def dgModObjToChG (k : FieldData) (G : FinGroup) (F : DgModObj k (mkBG k G)) :
    GChainComplex k G where
  complex := F.fiber PUnit.unit
  act := fun g n x =>
    shift (C := fun d => ((F.fiber PUnit.unit).mod d).Carrier) (Int.zero_add n)
      (F.act (b₁ := PUnit.unit) (b₂ := PUnit.unit) 0 n (deltaG k G g) x)
  act_add := fun g n x y =>
    (congrArg (shift (C := fun d => ((F.fiber PUnit.unit).mod d).Carrier) (Int.zero_add n))
      (F.act_add_right (b₁ := PUnit.unit) (b₂ := PUnit.unit) 0 n (deltaG k G g) x y)).trans
      (shift_add (F.fiber PUnit.unit).mod (Int.zero_add n) _ _)
  act_smul := fun g n a x =>
    (congrArg (shift (C := fun d => ((F.fiber PUnit.unit).mod d).Carrier) (Int.zero_add n))
      (F.act_smul_right (b₁ := PUnit.unit) (b₂ := PUnit.unit) 0 n a (deltaG k G g) x)).trans
      (shift_smul (F.fiber PUnit.unit).mod (Int.zero_add n) a _)
  act_d := fun g n x => by
    have hleib := F.act_leibniz (b₁ := PUnit.unit) (b₂ := PUnit.unit) 0 n (deltaG k G g) x
    have hzero : ((mkBG k G).Hom PUnit.unit PUnit.unit).d 0 (deltaG k G g) =
        (((mkBG k G).Hom PUnit.unit PUnit.unit).mod (0 + 1)).zero := rfl
    rw [hzero, dgMod_act_zero_left F (b₁ := PUnit.unit) (b₂ := PUnit.unit), shift_zero,
      ((F.fiber PUnit.unit).mod _).zero_add, signAct_zero_int] at hleib
    rw [← shift_d (F.fiber PUnit.unit) (Int.zero_add n), hleib, shift_trans]
  act_one := fun n x => F.act_id (b := PUnit.unit) n x
  act_mul := fun g h n x => by
    have hdelta : gAlgMul k G (deltaG k G g) (deltaG k G h) = deltaG k G (G.mul g h) := by
      funext u
      unfold gAlgMul
      rw [gFieldSum_eq]
      exact (gSum_delta_smul G (fieldAsKMod k) g (fun w => deltaG k G h (G.mul (G.inv w) u))).trans (by
        unfold deltaG
        rcases dec_em (G.equivFin u = G.equivFin (G.mul g h)) with hu | hu
        · have hug : u = G.mul g h := G.equivFin.injective hu
          subst hug
          rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul, if_pos rfl, if_pos rfl]
        · have hne : G.equivFin (G.mul (G.inv g) u) ≠ G.equivFin h := by
            intro heq
            have h2 : G.mul (G.inv g) u = h := G.equivFin.injective heq
            have h3 := congrArg (G.mul g) h2
            rw [← G.mul_assoc, G.mul_inv_cancel, G.one_mul] at h3
            exact hu (congrArg G.equivFin h3)
          rw [if_neg hne, if_neg hu])
    have hcomp := F.act_comp (b₁ := PUnit.unit) (b₂ := PUnit.unit) (b₃ := PUnit.unit)
      0 0 n (deltaG k G g) (deltaG k G h) x
    have hc0 : (mkBG k G).comp (X := PUnit.unit) (Y := PUnit.unit) (Z := PUnit.unit)
        0 0 (deltaG k G g) (deltaG k G h) = deltaG k G (G.mul g h) := hdelta
    rw [hc0] at hcomp
    have hsh := dgMod_act_shift_right F (b₁ := PUnit.unit) (b₂ := PUnit.unit) 0 (Int.zero_add n)
      (deltaG k G g) (F.act (b₁ := PUnit.unit) (b₂ := PUnit.unit) 0 n (deltaG k G h) x)
    rw [← hsh, shift_trans, ← hcomp, shift_trans]
    rfl

private lemma dgModObj_act_eq_sum (k : FieldData) (G : FinGroup) (F : DgModObj k (mkBG k G))
    (n : Int) (a : G.Carrier → k.Carrier) (x : ((F.fiber PUnit.unit).mod n).Carrier) :
    shift (C := fun d => ((F.fiber PUnit.unit).mod d).Carrier) (Int.zero_add n)
      (F.act (b₁ := PUnit.unit) (b₂ := PUnit.unit) 0 n a x) =
      gSum G ((F.fiber PUnit.unit).mod n) (fun g =>
        ((F.fiber PUnit.unit).mod n).smul (a g)
          (shift (C := fun d => ((F.fiber PUnit.unit).mod d).Carrier) (Int.zero_add n)
            (F.act (b₁ := PUnit.unit) (b₂ := PUnit.unit) 0 n (deltaG k G g) x))) := by
  have ha : a = gSum G (gAlgMod k G) (fun g => (gAlgMod k G).smul (a g) (deltaG k G g)) :=
    gAlg_expand k G a
  have h1 : F.act (b₁ := PUnit.unit) (b₂ := PUnit.unit) 0 n a x =
      gSum G ((F.fiber PUnit.unit).mod (0 + n))
        (fun g => F.act (b₁ := PUnit.unit) (b₂ := PUnit.unit) 0 n ((gAlgMod k G).smul (a g) (deltaG k G g)) x) := by
    calc F.act (b₁ := PUnit.unit) (b₂ := PUnit.unit) 0 n a x
        = F.act (b₁ := PUnit.unit) (b₂ := PUnit.unit) 0 n
            (gSum G (gAlgMod k G) (fun g => (gAlgMod k G).smul (a g) (deltaG k G g))) x := by rw [← ha]
      _ = gSum G ((F.fiber PUnit.unit).mod (0 + n))
            (fun g => F.act (b₁ := PUnit.unit) (b₂ := PUnit.unit) 0 n ((gAlgMod k G).smul (a g) (deltaG k G g)) x) :=
          gSum_map G (gAlgMod k G) ((F.fiber PUnit.unit).mod (0 + n))
            (fun f => F.act (b₁ := PUnit.unit) (b₂ := PUnit.unit) 0 n f x)
            (dgMod_act_zero_left F (b₁ := PUnit.unit) (b₂ := PUnit.unit) 0 n x)
            (fun f₁ f₂ => F.act_add_left 0 n f₁ f₂ x) _
  rw [h1, gSum_map G ((F.fiber PUnit.unit).mod (0 + n)) ((F.fiber PUnit.unit).mod n)
    (shift (C := fun d => ((F.fiber PUnit.unit).mod d).Carrier) (Int.zero_add n))
    (shift_zero _ _) (shift_add _ _)]
  apply gSum_congr G ((F.fiber PUnit.unit).mod n)
  intro g
  have hsmul : F.act (b₁ := PUnit.unit) (b₂ := PUnit.unit) 0 n
      ((gAlgMod k G).smul (a g) (deltaG k G g)) x =
      ((F.fiber PUnit.unit).mod (0 + n)).smul (a g)
        (F.act (b₁ := PUnit.unit) (b₂ := PUnit.unit) 0 n (deltaG k G g) x) :=
    F.act_smul_left (b₁ := PUnit.unit) (b₂ := PUnit.unit) 0 n (a g) (deltaG k G g) x
  rw [hsmul, shift_smul]

private def mkPhi (k : FieldData) (G : FinGroup) :
    DgCatIso (mkChG k G) (mkDgMod k (mkBG k G)) where
  toFun :=
    { obj := chGToDgModObj k G
      map := fun {X Y} n f =>
        { toFun := fun _ i x => f.toFun i x
          map_add := fun _ i x y => f.map_add i x y
          map_smul := fun _ i a x => f.map_smul i a x
          map_act := fun {b₁ b₂} m i a x => by
            dsimp only [mkChG, gHomComplex, gHomMod] at X Y f ⊢
            rcases dec_em (m = 0) with hm | hm
            · subst hm
              simp only [chGToDgModObj, dite_true, Int.mul_zero, signAct_zero_int]
              rw [← gHom_shift f (Int.zero_add i).symm, shift_trans]
              congr 1
              rw [gSum_map G (X.complex.mod i) (Y.complex.mod (i + n))
                (f.toFun i) (gHom_zero f i) (f.map_add i)]
              exact gSum_congr G (Y.complex.mod (i + n)) (fun g => by rw [f.map_smul, f.map_act g i x])
            · simp only [chGToDgModObj, hm, dite_false]
              rw [gHom_zero f, shift_zero, signAct_zero] }
      map_add := fun _ _ _ => rfl
      map_smul := fun _ _ _ => rfl
      map_d := fun _ _ => rfl
      map_id := fun _ => rfl
      map_comp := fun _ _ _ _ => rfl }
  invFun :=
    { obj := dgModObjToChG k G
      map := fun {F₁ F₂} n η =>
        { toFun := fun i x => η.toFun PUnit.unit i x
          map_add := fun i x y => η.map_add PUnit.unit i x y
          map_smul := fun i a x => η.map_smul PUnit.unit i a x
          map_act := fun g i x => by
            dsimp only [mkDgMod, dgModHomComplex, dgModHomMod, dgModObjToChG] at F₁ F₂ η ⊢
            have hact := η.map_act (b₁ := PUnit.unit) (b₂ := PUnit.unit) 0 i (deltaG k G g) x
            rw [← dgModHom_shift η PUnit.unit (Int.zero_add i), hact,
              Int.mul_zero, signAct_zero_int, shift_trans] }
      map_add := fun _ _ _ => rfl
      map_smul := fun _ _ _ => rfl
      map_d := fun _ _ => rfl
      map_id := fun _ => rfl
      map_comp := fun _ _ _ _ => rfl }
  left_inv_obj := fun X => by
    dsimp only [mkChG] at X ⊢
    apply gChainComplex_ext (X := dgModObjToChG k G (chGToDgModObj k G X)) (Y := X) rfl
    intro g n x
    change shift (C := fun d => (X.complex.mod d).Carrier) (Int.zero_add n)
      (shift (C := fun d => (X.complex.mod d).Carrier) (Int.zero_add n).symm
        (gSum G (X.complex.mod n) (fun u => (X.complex.mod n).smul (deltaG k G g u) (X.act u n x)))) =
      X.act g n x
    rw [shift_trans, shift_rfl, gSum_delta_smul G (X.complex.mod n) g (fun u => X.act u n x)]
  right_inv_obj := fun F => by
    apply dgModObj_ext_deg0 (funext (fun b => by cases b; rfl))
    intro b₁ b₂ m n f x
    cases b₁; cases b₂
    change (chGToDgModObj k G (dgModObjToChG k G F)).act m n f x = F.act m n f x
    rcases dec_em (m = 0) with hm | hm
    · subst hm
      simp only [chGToDgModObj, dgModObjToChG, dite_true]
      have hsum := dgModObj_act_eq_sum k G F n f x
      change shift (C := fun d => ((F.fiber PUnit.unit).mod d).Carrier) (Int.zero_add n).symm
        (gSum G ((F.fiber PUnit.unit).mod n) (fun g =>
          ((F.fiber PUnit.unit).mod n).smul (f g)
            (shift (C := fun d => ((F.fiber PUnit.unit).mod d).Carrier) (Int.zero_add n)
              (F.act (b₁ := PUnit.unit) (b₂ := PUnit.unit) 0 n (deltaG k G g) x)))) =
        F.act (b₁ := PUnit.unit) (b₂ := PUnit.unit) 0 n f x
      rw [← hsum, shift_trans, shift_rfl]
    · simp only [chGToDgModObj, dgModObjToChG, hm, dite_false]
      have hf : f = (((mkBG k G).Hom PUnit.unit PUnit.unit).mod m).zero :=
        deg0Complex_ne0_eq (gAlgMod k G) hm f _
      rw [hf]
      exact (dgMod_act_zero_left F (b₁ := PUnit.unit) (b₂ := PUnit.unit) m n x).symm
  left_inv_map := fun {X Y} n f => by
    dsimp only [mkChG, gHomComplex, gHomMod] at X Y f ⊢
    have hinv : ∀ (Z : GChainComplex k G), dgModObjToChG k G (chGToDgModObj k G Z) = Z := fun Z => by
      apply gChainComplex_ext (X := dgModObjToChG k G (chGToDgModObj k G Z)) (Y := Z) rfl
      intro g m x
      change shift (C := fun d => (Z.complex.mod d).Carrier) (Int.zero_add m)
        (shift (C := fun d => (Z.complex.mod d).Carrier) (Int.zero_add m).symm
          (gSum G (Z.complex.mod m)
            (fun u => (Z.complex.mod m).smul (deltaG k G g u) (Z.act u m x)))) = Z.act g m x
      rw [shift_trans, shift_rfl, gSum_delta_smul G (Z.complex.mod m) g (fun u => Z.act u m x)]
    apply gHomMap_ext
    intro i x
    have hcast2 : ∀ {X' Y' : GChainComplex k G} (pX : X' = X) (pY : Y' = Y)
        (pCx : X'.complex = X.complex) (pCy : Y'.complex = Y.complex) (g : GHomMap X Y n)
        (y : (X'.complex.mod i).Carrier),
        (cast (by rw [pX, pY]) g : GHomMap X' Y' n).toFun i y =
          cast (by rw [pCy]) (g.toFun i (cast (by rw [pCx]) y)) := by
      intro X' Y' pX pY pCx pCy g y; subst pX; subst pY; rfl
    exact (hcast2 (hinv X) (hinv Y) rfl rfl f x).symm
  right_inv_map := fun {F₁ F₂} n η => by
    dsimp only [mkDgMod, dgModHomComplex, dgModHomMod] at F₁ F₂ η ⊢
    have hinv : ∀ (F : DgModObj k (mkBG k G)), chGToDgModObj k G (dgModObjToChG k G F) = F := fun F => by
      apply dgModObj_ext_deg0 (funext (fun b => by cases b; rfl))
      intro b₁ b₂ m r f x; cases b₁; cases b₂
      change (chGToDgModObj k G (dgModObjToChG k G F)).act m r f x = F.act m r f x
      rcases dec_em (m = 0) with hm | hm
      · subst hm
        simp only [chGToDgModObj, dgModObjToChG, dite_true]
        have hsum := dgModObj_act_eq_sum k G F r f x
        change shift (C := fun d => ((F.fiber PUnit.unit).mod d).Carrier) (Int.zero_add r).symm
          (gSum G ((F.fiber PUnit.unit).mod r) (fun g =>
            ((F.fiber PUnit.unit).mod r).smul (f g)
              (shift (C := fun d => ((F.fiber PUnit.unit).mod d).Carrier) (Int.zero_add r)
                (F.act (b₁ := PUnit.unit) (b₂ := PUnit.unit) 0 r (deltaG k G g) x)))) =
          F.act (b₁ := PUnit.unit) (b₂ := PUnit.unit) 0 r f x
        rw [← hsum, shift_trans, shift_rfl]
      · simp only [chGToDgModObj, dgModObjToChG, hm, dite_false]
        have hf : f = (((mkBG k G).Hom PUnit.unit PUnit.unit).mod m).zero :=
          deg0Complex_ne0_eq (gAlgMod k G) hm f _
        rw [hf]
        exact (dgMod_act_zero_left F (b₁ := PUnit.unit) (b₂ := PUnit.unit) m r x).symm
    apply dgModHom_ext
    intro b i x
    cases b
    have hcast2 : ∀ {A B : DgModObj k (mkBG k G)} (pA : A = F₁) (pB : B = F₂)
        (pFa : A.fiber = F₁.fiber) (pFb : B.fiber = F₂.fiber) (u : DgModHom F₁ F₂ n)
        (y : ((A.fiber PUnit.unit).mod i).Carrier),
        (cast (by rw [pA, pB]) u : DgModHom A B n).toFun PUnit.unit i y =
          cast (by rw [pFb]) (u.toFun PUnit.unit i (cast (by rw [pFa]) y)) := by
      intro A B pA pB pFa pFb u y; subst pA; subst pB; rfl
    exact (hcast2 (hinv F₁) (hinv F₂)
      (funext (fun b => by cases b; rfl)) (funext (fun b => by cases b; rfl)) η x).symm

private def mkPsi (k : FieldData) (G H : FinGroup) :
    DgCatIso (mkNaiveTensorBG k G H) (mkBG k (mkProdFinGroup G H)) where
  toFun :=
    { obj := fun _ => PUnit.unit
      map := fun {_ _} n f =>
        if hn : n = 0 then
          let F : G.Carrier → H.Carrier → k.Carrier :=
            shift (C := fun d => (((mkNaiveTensorBG k G H).Hom _ _).mod d).Carrier) hn f
          shift (C := fun d => (((mkBG k (mkProdFinGroup G H)).Hom _ _).mod d).Carrier) hn.symm
            (fun p => F p.1 p.2)
        else (((mkBG k (mkProdFinGroup G H)).Hom _ _).mod n).zero
      map_add := fun n f₁ f₂ => by
        rcases dec_em (n = 0) with hn | hn
        · subst hn; rfl
        · exact deg0Complex_ne0_eq (gAlgMod k (mkProdFinGroup G H)) hn _ _
      map_smul := fun n c f => by
        rcases dec_em (n = 0) with hn | hn
        · subst hn; rfl
        · exact deg0Complex_ne0_eq (gAlgMod k (mkProdFinGroup G H)) hn _ _
      map_d := fun n f => by
        rcases dec_em (n + 1 = 0) with hn1 | hn1
        · simp only [hn1, dite_true]
          have hd0 : ((mkNaiveTensorBG k G H).Hom _ _).d n f = (((mkNaiveTensorBG k G H).Hom _ _).mod (n + 1)).zero := rfl
          rw [hd0, shift_zero]
          exact shift_zero ((mkBG k (mkProdFinGroup G H)).Hom _ _).mod hn1.symm
        · exact deg0Complex_ne0_eq (gAlgMod k (mkProdFinGroup G H)) hn1 _ _
      map_id := fun _ => funext (uncurry_pureTensor_one k G H)
      map_comp := fun m n f₁ f₂ => by
        rcases dec_em (m = 0) with hm | hm
        · rcases dec_em (n = 0) with hn | hn
          · subst hm; subst hn
            exact funext (fun p => uncurry_tensorAlgMul k G H f₁ f₂ p.1 p.2)
          · have hmn : m + n ≠ 0 := by omega
            exact deg0Complex_ne0_eq (gAlgMod k (mkProdFinGroup G H)) hmn _ _
        · rcases dec_em (m + n = 0) with hmn | hmn
          · dsimp only [mkNaiveTensorBG, mkBG, mkDeg0DgCat]
            simp only [hm, hmn, dite_true, dite_false, shift_zero]
            exact shift_zero (deg0Complex (gAlgMod k (mkProdFinGroup G H))).mod hmn.symm
          · exact deg0Complex_ne0_eq (gAlgMod k (mkProdFinGroup G H)) hmn _ _ }
  invFun :=
    { obj := fun _ => (PUnit.unit, PUnit.unit)
      map := fun {_ _} n f =>
        if hn : n = 0 then
          let F : G.Carrier × H.Carrier → k.Carrier :=
            shift (C := fun d => (((mkBG k (mkProdFinGroup G H)).Hom _ _).mod d).Carrier) hn f
          shift (C := fun d => (((mkNaiveTensorBG k G H).Hom _ _).mod d).Carrier) hn.symm
            (fun g h => F (g, h))
        else (((mkNaiveTensorBG k G H).Hom _ _).mod n).zero
      map_add := fun n f₁ f₂ => by
        rcases dec_em (n = 0) with hn | hn
        · subst hn; rfl
        · exact deg0Complex_ne0_eq (tensorAlgMod k G H) hn _ _
      map_smul := fun n c f => by
        rcases dec_em (n = 0) with hn | hn
        · subst hn; rfl
        · exact deg0Complex_ne0_eq (tensorAlgMod k G H) hn _ _
      map_d := fun n f => by
        rcases dec_em (n + 1 = 0) with hn1 | hn1
        · simp only [hn1, dite_true]
          have hd0 : ((mkBG k (mkProdFinGroup G H)).Hom _ _).d n f = (((mkBG k (mkProdFinGroup G H)).Hom _ _).mod (n + 1)).zero := rfl
          rw [hd0, shift_zero]
          exact shift_zero ((mkNaiveTensorBG k G H).Hom _ _).mod hn1.symm
        · exact deg0Complex_ne0_eq (tensorAlgMod k G H) hn1 _ _
      map_id := fun _ => funext (fun g => funext (fun h => (uncurry_pureTensor_one k G H (g, h)).symm))
      map_comp := fun m n f₁ f₂ => by
        rcases dec_em (m = 0) with hm | hm
        · rcases dec_em (n = 0) with hn | hn
          · subst hm; subst hn
            exact funext (fun g => funext (fun h => (uncurry_tensorAlgMul k G H (fun a b => f₁ (a, b)) (fun a b => f₂ (a, b)) g h).symm))
          · have hmn : m + n ≠ 0 := by omega
            exact deg0Complex_ne0_eq (tensorAlgMod k G H) hmn _ _
        · rcases dec_em (m + n = 0) with hmn | hmn
          · dsimp only [mkNaiveTensorBG, mkBG, mkDeg0DgCat]
            simp only [hm, hmn, dite_true, dite_false, shift_zero]
            exact shift_zero (deg0Complex (tensorAlgMod k G H)).mod hmn.symm
          · exact deg0Complex_ne0_eq (tensorAlgMod k G H) hmn _ _ }
  left_inv_obj := fun p => by cases p; rfl
  right_inv_obj := fun p => by cases p; rfl
  left_inv_map := fun {X Y} n f => by
    cases X; cases Y
    rcases dec_em (n = 0) with hn | hn
    · subst hn; rfl
    · exact deg0Complex_ne0_eq (tensorAlgMod k G H) hn _ _
  right_inv_map := fun {X Y} n f => by
    cases X; cases Y
    rcases dec_em (n = 0) with hn | hn
    · subst hn; rfl
    · exact deg0Complex_ne0_eq (gAlgMod k (mkProdFinGroup G H)) hn _ _

private lemma eq_hom_carrier.{u} {k : FieldData} (B : DgCategory.{u} k)
    {a₁ a₂ b₁ b₂ : B.Obj} (h₁ : a₁ = a₂) (h₂ : b₁ = b₂) (m : Int) :
    ((B.Hom a₁ b₁).mod m).Carrier = ((B.Hom a₂ b₂).mod m).Carrier := by
  subst h₁; subst h₂; rfl

/-- Pullback of dg-modules along a dg-category isomorphism. -/
private def pullbackDgModObj {k : FieldData} {B₁ B₂ : DgCategory.{0} k}
    (Ψ : DgFunctor B₁ B₂) (F : DgModObj k B₂) : DgModObj k B₁ where
  fiber := fun b => F.fiber (Ψ.obj b)
  act := fun m n f x => F.act m n (Ψ.map m f) x
  act_add_left := fun m n f₁ f₂ x => by rw [Ψ.map_add, F.act_add_left]
  act_add_right := fun m n f x₁ x₂ => F.act_add_right m n _ x₁ x₂
  act_smul_left := fun m n a f x => by rw [Ψ.map_smul, F.act_smul_left]
  act_smul_right := fun m n a f x => F.act_smul_right m n a _ x
  act_id := fun n x => by rw [Ψ.map_id, F.act_id]
  act_comp := fun m n r f g x => by rw [Ψ.map_comp, F.act_comp]
  act_leibniz := fun m n f x => by rw [F.act_leibniz, Ψ.map_d]

private def pullbackDgModIso {k : FieldData} {B₁ B₂ : DgCategory.{0} k}
    (Ψ : DgCatIso B₁ B₂) :
    DgCatIso (mkDgMod k B₂) (mkDgMod k B₁) where
  toFun :=
    { obj := pullbackDgModObj Ψ.toFun
      map := fun {_ _} n η =>
        { toFun := fun b i x => η.toFun (Ψ.toFun.obj b) i x
          map_add := fun b i x y => η.map_add (Ψ.toFun.obj b) i x y
          map_smul := fun b i a x => η.map_smul (Ψ.toFun.obj b) i a x
          map_act := fun m i f x => η.map_act m i (Ψ.toFun.map m f) x }
      map_add := fun _ _ _ => rfl
      map_smul := fun _ _ _ => rfl
      map_d := fun _ _ => rfl
      map_id := fun _ => rfl
      map_comp := fun _ _ _ _ => rfl }
  invFun :=
    { obj := pullbackDgModObj Ψ.invFun
      map := fun {_ _} n η =>
        { toFun := fun b i x => η.toFun (Ψ.invFun.obj b) i x
          map_add := fun b i x y => η.map_add (Ψ.invFun.obj b) i x y
          map_smul := fun b i a x => η.map_smul (Ψ.invFun.obj b) i a x
          map_act := fun m i f x => η.map_act m i (Ψ.invFun.map m f) x }
      map_add := fun _ _ _ => rfl
      map_smul := fun _ _ _ => rfl
      map_d := fun _ _ => rfl
      map_id := fun _ => rfl
      map_comp := fun _ _ _ _ => rfl }
  left_inv_obj := fun F => by
    have hact_cast : ∀ {a₁ a₂ b₁ b₂ : B₂.Obj} (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (m n : Int)
        (f : ((B₂.Hom b₁ b₂).mod m).Carrier) (x : ((F.fiber a₁).mod n).Carrier),
        cast (congrArg (fun b => ((F.fiber b).mod (m + n)).Carrier) h₂)
          (F.act m n (cast (eq_hom_carrier B₂ h₁.symm h₂.symm m) f) x) =
          F.act m n f (cast (congrArg (fun b => ((F.fiber b).mod n).Carrier) h₁) x) := by
      intro a₁ a₂ b₁ b₂ h₁ h₂ m n f x; subst h₁; subst h₂; rfl
    have hfib : (pullbackDgModObj Ψ.invFun (pullbackDgModObj Ψ.toFun F)).fiber = F.fiber :=
      funext (fun b => congrArg F.fiber (Ψ.right_inv_obj b))
    apply dgModObj_ext_deg0 hfib
    intro b₁ b₂ m n f x
    change cast _ (F.act m n (Ψ.toFun.map m (Ψ.invFun.map m f)) x) = F.act m n f (cast _ x)
    rw [Ψ.right_inv_map]
    exact hact_cast (Ψ.right_inv_obj b₁) (Ψ.right_inv_obj b₂) m n f x
  right_inv_obj := fun F => by
    have hact_cast : ∀ {a₁ a₂ b₁ b₂ : B₁.Obj} (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (m n : Int)
        (f : ((B₁.Hom b₁ b₂).mod m).Carrier) (x : ((F.fiber a₁).mod n).Carrier),
        cast (congrArg (fun b => ((F.fiber b).mod (m + n)).Carrier) h₂)
          (F.act m n (cast (eq_hom_carrier B₁ h₁.symm h₂.symm m) f) x) =
          F.act m n f (cast (congrArg (fun b => ((F.fiber b).mod n).Carrier) h₁) x) := by
      intro a₁ a₂ b₁ b₂ h₁ h₂ m n f x; subst h₁; subst h₂; rfl
    have hfib : (pullbackDgModObj Ψ.toFun (pullbackDgModObj Ψ.invFun F)).fiber = F.fiber :=
      funext (fun b => congrArg F.fiber (Ψ.left_inv_obj b))
    apply dgModObj_ext_deg0 hfib
    intro b₁ b₂ m n f x
    change cast _ (F.act m n (Ψ.invFun.map m (Ψ.toFun.map m f)) x) = F.act m n f (cast _ x)
    rw [Ψ.left_inv_map]
    exact hact_cast (Ψ.left_inv_obj b₁) (Ψ.left_inv_obj b₂) m n f x
  left_inv_map := fun {F₁ F₂} n η => by
    dsimp only [mkDgMod, dgModHomComplex, dgModHomMod] at F₁ F₂ η ⊢
    have hinv : ∀ (F : DgModObj k B₂), pullbackDgModObj Ψ.invFun (pullbackDgModObj Ψ.toFun F) = F := fun F => by
      have hact_cast : ∀ {a₁ a₂ b₁ b₂ : B₂.Obj} (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (m r : Int)
          (f : ((B₂.Hom b₁ b₂).mod m).Carrier) (x : ((F.fiber a₁).mod r).Carrier),
          cast (congrArg (fun b => ((F.fiber b).mod (m + r)).Carrier) h₂)
            (F.act m r (cast (eq_hom_carrier B₂ h₁.symm h₂.symm m) f) x) =
            F.act m r f (cast (congrArg (fun b => ((F.fiber b).mod r).Carrier) h₁) x) := by
        intro a₁ a₂ b₁ b₂ h₁ h₂ m r f x; subst h₁; subst h₂; rfl
      have hfib : (pullbackDgModObj Ψ.invFun (pullbackDgModObj Ψ.toFun F)).fiber = F.fiber :=
        funext (fun b => congrArg F.fiber (Ψ.right_inv_obj b))
      apply dgModObj_ext_deg0 hfib
      intro b₁ b₂ m r f x
      change cast _ (F.act m r (Ψ.toFun.map m (Ψ.invFun.map m f)) x) = F.act m r f (cast _ x)
      rw [Ψ.right_inv_map]
      exact hact_cast (Ψ.right_inv_obj b₁) (Ψ.right_inv_obj b₂) m r f x
    apply dgModHom_ext
    intro b i x
    have hcast2 : ∀ {A B : DgModObj k B₂} (pA : A = F₁) (pB : B = F₂)
        (pFa : A.fiber b = F₁.fiber b) (pFb : B.fiber b = F₂.fiber b) (u : DgModHom F₁ F₂ n)
        (y : ((A.fiber b).mod i).Carrier),
        (cast (by rw [pA, pB]) u : DgModHom A B n).toFun b i y =
          cast (by rw [pFb]) (u.toFun b i (cast (by rw [pFa]) y)) := by
      intro A B pA pB pFa pFb u y; subst pA; subst pB; rfl
    rw [hcast2 (hinv F₁) (hinv F₂) (congrArg F₁.fiber (Ψ.right_inv_obj b)) (congrArg F₂.fiber (Ψ.right_inv_obj b)) η x]
    have hmap : ∀ {c : B₂.Obj} (hb : c = b) (y : ((F₁.fiber c).mod i).Carrier),
        η.toFun c i y = cast (by rw [hb]) (η.toFun b i (cast (by rw [hb]) y)) := by
      intro c hb y; subst hb; rfl
    exact hmap (Ψ.right_inv_obj b) x
  right_inv_map := fun {F₁ F₂} n η => by
    dsimp only [mkDgMod, dgModHomComplex, dgModHomMod] at F₁ F₂ η ⊢
    have hinv : ∀ (F : DgModObj k B₁), pullbackDgModObj Ψ.toFun (pullbackDgModObj Ψ.invFun F) = F := fun F => by
      have hact_cast : ∀ {a₁ a₂ b₁ b₂ : B₁.Obj} (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (m r : Int)
          (f : ((B₁.Hom b₁ b₂).mod m).Carrier) (x : ((F.fiber a₁).mod r).Carrier),
          cast (congrArg (fun b => ((F.fiber b).mod (m + r)).Carrier) h₂)
            (F.act m r (cast (eq_hom_carrier B₁ h₁.symm h₂.symm m) f) x) =
            F.act m r f (cast (congrArg (fun b => ((F.fiber b).mod r).Carrier) h₁) x) := by
        intro a₁ a₂ b₁ b₂ h₁ h₂ m r f x; subst h₁; subst h₂; rfl
      have hfib : (pullbackDgModObj Ψ.toFun (pullbackDgModObj Ψ.invFun F)).fiber = F.fiber :=
        funext (fun b => congrArg F.fiber (Ψ.left_inv_obj b))
      apply dgModObj_ext_deg0 hfib
      intro b₁ b₂ m r f x
      change cast _ (F.act m r (Ψ.invFun.map m (Ψ.toFun.map m f)) x) = F.act m r f (cast _ x)
      rw [Ψ.left_inv_map]
      exact hact_cast (Ψ.left_inv_obj b₁) (Ψ.left_inv_obj b₂) m r f x
    apply dgModHom_ext
    intro b i x
    have hcast2 : ∀ {A B : DgModObj k B₁} (pA : A = F₁) (pB : B = F₂)
        (pFa : A.fiber b = F₁.fiber b) (pFb : B.fiber b = F₂.fiber b) (u : DgModHom F₁ F₂ n)
        (y : ((A.fiber b).mod i).Carrier),
        (cast (by rw [pA, pB]) u : DgModHom A B n).toFun b i y =
          cast (by rw [pFb]) (u.toFun b i (cast (by rw [pFa]) y)) := by
      intro A B pA pB pFa pFb u y; subst pA; subst pB; rfl
    rw [hcast2 (hinv F₁) (hinv F₂) (congrArg F₁.fiber (Ψ.left_inv_obj b)) (congrArg F₂.fiber (Ψ.left_inv_obj b)) η x]
    have hmap : ∀ {c : B₁.Obj} (hb : c = b) (y : ((F₁.fiber c).mod i).Carrier),
        η.toFun c i y = cast (by rw [hb]) (η.toFun b i (cast (by rw [hb]) y)) := by
      intro c hb y; subst hb; rfl
    exact hmap (Ψ.left_inv_obj b) x

/-- Composition of dg-category isomorphisms. -/
private def compDgCatIso.{u, v, w} {k : FieldData}
    {C : DgCategory.{u} k} {D : DgCategory.{v} k} {E : DgCategory.{w} k}
    (Φ₁ : DgCatIso C D) (Φ₂ : DgCatIso D E) : DgCatIso C E where
  toFun :=
    { obj := fun X => Φ₂.toFun.obj (Φ₁.toFun.obj X)
      map := fun n f => Φ₂.toFun.map n (Φ₁.toFun.map n f)
      map_add := fun n f g => by rw [Φ₁.toFun.map_add, Φ₂.toFun.map_add]
      map_smul := fun n a f => by rw [Φ₁.toFun.map_smul, Φ₂.toFun.map_smul]
      map_d := fun n f => by rw [Φ₁.toFun.map_d, Φ₂.toFun.map_d]
      map_id := fun X => by rw [Φ₁.toFun.map_id, Φ₂.toFun.map_id]
      map_comp := fun m n f g => by rw [Φ₁.toFun.map_comp, Φ₂.toFun.map_comp] }
  invFun :=
    { obj := fun Z => Φ₁.invFun.obj (Φ₂.invFun.obj Z)
      map := fun n f => Φ₁.invFun.map n (Φ₂.invFun.map n f)
      map_add := fun n f g => by rw [Φ₂.invFun.map_add, Φ₁.invFun.map_add]
      map_smul := fun n a f => by rw [Φ₂.invFun.map_smul, Φ₁.invFun.map_smul]
      map_d := fun n f => by rw [Φ₂.invFun.map_d, Φ₁.invFun.map_d]
      map_id := fun Z => by rw [Φ₂.invFun.map_id, Φ₁.invFun.map_id]
      map_comp := fun m n f g => by rw [Φ₂.invFun.map_comp, Φ₁.invFun.map_comp] }
  left_inv_obj := fun X => by dsimp only; rw [Φ₂.left_inv_obj, Φ₁.left_inv_obj]
  right_inv_obj := fun Z => by dsimp only; rw [Φ₁.right_inv_obj, Φ₂.right_inv_obj]
  left_inv_map := fun {X Y} n f => by
    dsimp only
    rw [Φ₂.left_inv_map]
    have h1 := Φ₂.left_inv_obj (Φ₁.toFun.obj X)
    have h2 := Φ₂.left_inv_obj (Φ₁.toFun.obj Y)
    have hmap : ∀ {A₁ B₁ A₂ B₂ : D.Obj} (p₁ : A₁ = A₂) (p₂ : B₁ = B₂)
        (g : ((D.Hom A₁ B₁).mod n).Carrier),
        Φ₁.invFun.map n (cast (eq_hom_carrier D p₁ p₂ n) g) =
          cast (eq_hom_carrier C (congrArg Φ₁.invFun.obj p₁) (congrArg Φ₁.invFun.obj p₂) n)
            (Φ₁.invFun.map n g) := by
      intro A₁ B₁ A₂ B₂ p₁ p₂ g; subst p₁; subst p₂; rfl
    rw [hmap h1.symm h2.symm, Φ₁.left_inv_map]
    have hcast : ∀ {α β γ : Type} (p : α = β) (q : β = γ) (x : α),
        cast q (cast p x) = cast (p.trans q) x := by
      intro α β γ p q x; subst p; subst q; rfl
    rw [hcast]
  right_inv_map := fun {X Y} n f => by
    dsimp only
    rw [Φ₁.right_inv_map]
    have h1 := Φ₁.right_inv_obj (Φ₂.invFun.obj X)
    have h2 := Φ₁.right_inv_obj (Φ₂.invFun.obj Y)
    have hmap : ∀ {A₁ B₁ A₂ B₂ : D.Obj} (p₁ : A₁ = A₂) (p₂ : B₁ = B₂)
        (g : ((D.Hom A₁ B₁).mod n).Carrier),
        Φ₂.toFun.map n (cast (eq_hom_carrier D p₁ p₂ n) g) =
          cast (eq_hom_carrier E (congrArg Φ₂.toFun.obj p₁) (congrArg Φ₂.toFun.obj p₂) n)
            (Φ₂.toFun.map n g) := by
      intro A₁ B₁ A₂ B₂ p₁ p₂ g; subst p₁; subst p₂; rfl
    rw [hmap h1.symm h2.symm, Φ₂.right_inv_map]
    have hcast : ∀ {α β γ : Type} (p : α = β) (q : β = γ) (x : α),
        cast q (cast p x) = cast (p.trans q) x := by
      intro α β γ p q x; subst p; subst q; rfl
    rw [hcast]

private lemma part1_affirmative :
    ∀ (k : FieldData) (G H : FinGroup),
      ∃ (GH : FinGroup) (hGH : IsProdFinGroup G H GH)
        (C_G C_H C_GH : DgCategory.{1} k)
        (hC_G : IsChG k G C_G) (hC_H : IsChG k H C_H) (hC_GH : IsChG k GH C_GH)
        (B_G B_H B_GH T_GH : DgCategory.{0} k)
        (hB_G : IsBG k G B_G) (hB_H : IsBG k H B_H)
        (hB_GH : IsBG k GH B_GH) (hT_GH : IsNaiveTensorBG k G H T_GH)
        (M_G M_H M_T : DgCategory.{1} k)
        (hM_G : IsDgMod k B_G M_G) (hM_H : IsDgMod k B_H M_H) (hM_T : IsDgMod k T_GH M_T)
        (Φ_G : DgCatIso C_G M_G)
        (Φ_H : DgCatIso C_H M_H)
        (Ψ : DgCatIso T_GH B_GH)
        (Θ : DgCatIso C_GH M_T),
        (∀ (a : G.Carrier → k.Carrier) (b : H.Carrier → k.Carrier) (gh : GH.Carrier),
          hB_GH.hom0Equiv
            (cast (by
              have h1 : Ψ.toFun.obj (hT_GH.objEquiv.symm (PUnit.unit, PUnit.unit)) =
                  hB_GH.objEquiv.symm PUnit.unit := by
                apply hB_GH.objEquiv.injective; cases hB_GH.objEquiv _; rfl
              rw [h1])
              (Ψ.toFun.map 0 (hT_GH.hom0Equiv.symm (pureTensor k G H a b)))) gh =
            k.mul (a (hGH.equiv gh).1) (b (hGH.equiv gh).2)) ∧
        (∀ (X : C_G.Obj),
          ∃ (eX : ∀ n, ((hC_G.objEquiv X).complex.mod n).Carrier ≃
              (((hM_G.objEquiv (Φ_G.toFun.obj X)).fiber (hB_G.objEquiv.symm PUnit.unit)).mod n).Carrier),
            ∀ (n : Int) (a : G.Carrier → k.Carrier)
              (x : ((hC_G.objEquiv X).complex.mod n).Carrier),
              shift (C := fun d => (((hM_G.objEquiv (Φ_G.toFun.obj X)).fiber
                (hB_G.objEquiv.symm PUnit.unit)).mod d).Carrier) (Int.zero_add n)
                ((hM_G.objEquiv (Φ_G.toFun.obj X)).act 0 n (hB_G.hom0Equiv.symm a) (eX n x)) =
                eX n (gSum G ((hC_G.objEquiv X).complex.mod n)
                  (fun g => ((hC_G.objEquiv X).complex.mod n).smul (a g)
                    ((hC_G.objEquiv X).act g n x)))) ∧
        (∀ (Y : C_H.Obj),
          ∃ (eY : ∀ n, ((hC_H.objEquiv Y).complex.mod n).Carrier ≃
              (((hM_H.objEquiv (Φ_H.toFun.obj Y)).fiber (hB_H.objEquiv.symm PUnit.unit)).mod n).Carrier),
            ∀ (n : Int) (b : H.Carrier → k.Carrier)
              (y : ((hC_H.objEquiv Y).complex.mod n).Carrier),
              shift (C := fun d => (((hM_H.objEquiv (Φ_H.toFun.obj Y)).fiber
                (hB_H.objEquiv.symm PUnit.unit)).mod d).Carrier) (Int.zero_add n)
                ((hM_H.objEquiv (Φ_H.toFun.obj Y)).act 0 n (hB_H.hom0Equiv.symm b) (eY n y)) =
                eY n (gSum H ((hC_H.objEquiv Y).complex.mod n)
                  (fun h => ((hC_H.objEquiv Y).complex.mod n).smul (b h)
                    ((hC_H.objEquiv Y).act h n y)))) ∧
        (∀ (Z : C_GH.Obj),
          ∃ (eZ : ∀ n, ((hC_GH.objEquiv Z).complex.mod n).Carrier ≃
              (((hM_T.objEquiv (Θ.toFun.obj Z)).fiber
                (hT_GH.objEquiv.symm (PUnit.unit, PUnit.unit))).mod n).Carrier),
            ∀ (n : Int) (a : G.Carrier → k.Carrier) (b : H.Carrier → k.Carrier)
              (z : ((hC_GH.objEquiv Z).complex.mod n).Carrier),
              shift (C := fun d => (((hM_T.objEquiv (Θ.toFun.obj Z)).fiber
                (hT_GH.objEquiv.symm (PUnit.unit, PUnit.unit))).mod d).Carrier) (Int.zero_add n)
                ((hM_T.objEquiv (Θ.toFun.obj Z)).act 0 n
                  (hT_GH.hom0Equiv.symm (pureTensor k G H a b)) (eZ n z)) =
                eZ n (gSum G ((hC_GH.objEquiv Z).complex.mod n) (fun g =>
                  gSum H ((hC_GH.objEquiv Z).complex.mod n) (fun h =>
                    ((hC_GH.objEquiv Z).complex.mod n).smul (k.mul (a g) (b h))
                      ((hC_GH.objEquiv Z).act (hGH.equiv.symm (g, h)) n z))))) := by
  intro k G H
  let GH := mkProdFinGroup G H
  let hGH := mkIsProdFinGroup G H
  let C_G := mkChG k G
  let C_H := mkChG k H
  let C_GH := mkChG k GH
  let B_G := mkBG k G
  let B_H := mkBG k H
  let B_GH := mkBG k GH
  let T_GH := mkNaiveTensorBG k G H
  let M_G := mkDgMod k B_G
  let M_H := mkDgMod k B_H
  let M_T := mkDgMod k T_GH
  let Φ_G := mkPhi k G
  let Φ_H := mkPhi k H
  let Ψ := mkPsi k G H
  let Θ := compDgCatIso (mkPhi k GH) (pullbackDgModIso Ψ)
  refine ⟨GH, hGH, C_G, C_H, C_GH, mkIsChG k G, mkIsChG k H, mkIsChG k GH,
    B_G, B_H, B_GH, T_GH, mkIsBG k G, mkIsBG k H, mkIsBG k GH, mkIsNaiveTensorBG k G H,
    M_G, M_H, M_T, mkIsDgMod k B_G, mkIsDgMod k B_H, mkIsDgMod k T_GH,
    Φ_G, Φ_H, Ψ, Θ, ?_, ?_, ?_, ?_⟩
  · intro a b gh
    rfl
  · intro X
    refine ⟨fun _ => Equiv.refl _, ?_⟩
    intro n a x
    change shift (C := fun d => (X.complex.mod d).Carrier) (Int.zero_add n)
      (shift (C := fun d => (X.complex.mod d).Carrier) (Int.zero_add n).symm
        (gSum G (X.complex.mod n) (fun g => (X.complex.mod n).smul (a g) (X.act g n x)))) =
      gSum G (X.complex.mod n) (fun g => (X.complex.mod n).smul (a g) (X.act g n x))
    rw [shift_trans, shift_rfl]
  · intro Y
    refine ⟨fun _ => Equiv.refl _, ?_⟩
    intro n b y
    change shift (C := fun d => (Y.complex.mod d).Carrier) (Int.zero_add n)
      (shift (C := fun d => (Y.complex.mod d).Carrier) (Int.zero_add n).symm
        (gSum H (Y.complex.mod n) (fun h => (Y.complex.mod n).smul (b h) (Y.act h n y)))) =
      gSum H (Y.complex.mod n) (fun h => (Y.complex.mod n).smul (b h) (Y.act h n y))
    rw [shift_trans, shift_rfl]
  · intro Z
    refine ⟨fun _ => Equiv.refl _, ?_⟩
    intro n a b z
    change shift (C := fun d => (Z.complex.mod d).Carrier) (Int.zero_add n)
      (shift (C := fun d => (Z.complex.mod d).Carrier) (Int.zero_add n).symm
        (gSum (mkProdFinGroup G H) (Z.complex.mod n) (fun p =>
          (Z.complex.mod n).smul (k.mul (a p.1) (b p.2)) (Z.act p n z)))) =
      gSum G (Z.complex.mod n) (fun g =>
        gSum H (Z.complex.mod n) (fun h =>
          (Z.complex.mod n).smul (k.mul (a g) (b h)) (Z.act (g, h) n z)))
    rw [shift_trans, shift_rfl]
    exact gSum_prod G H (Z.complex.mod n) (fun p => (Z.complex.mod n).smul (k.mul (a p.1) (b p.2)) (Z.act p n z))

/-! ## Section 5: Parts 2 & 3 — Concrete F_3, Z/2Z obstruction to naive external tensors -/

private def mkCounterexampleM : GChainComplex F3Data (mkProdFinGroup Z2Group Z2Group) where
  complex := deg0Complex (finVecMod F3Data 2)
  act := fun gh n =>
    if hn : n = 0 then
      fun u =>
        let v : Fin 2 → Fin 3 :=
          shift (C := fun d => ((deg0Complex (finVecMod F3Data 2)).mod d).Carrier) hn u
        let v' : Fin 2 → Fin 3 := fun i =>
          if i = ⟨0, by decide⟩ then v ⟨0, by decide⟩
          else if (gh.1.val + gh.2.val) % 2 = 0 then v ⟨1, by decide⟩
          else F3Data.neg (v ⟨1, by decide⟩)
        shift (C := fun d => ((deg0Complex (finVecMod F3Data 2)).mod d).Carrier) hn.symm v'
    else fun u => u
  act_add := fun gh n u₁ u₂ => by
    rcases dec_em (n = 0) with hn | hn
    · subst hn
      funext i
      rcases i with ⟨i, hi⟩
      match i, hi with
      | 0, _ => rfl
      | 1, _ =>
        change (if (gh.1.val + gh.2.val) % 2 = 0 then F3Data.add (u₁ ⟨1, by decide⟩) (u₂ ⟨1, by decide⟩)
          else F3Data.neg (F3Data.add (u₁ ⟨1, by decide⟩) (u₂ ⟨1, by decide⟩))) =
          F3Data.add
            (if (gh.1.val + gh.2.val) % 2 = 0 then u₁ ⟨1, by decide⟩ else F3Data.neg (u₁ ⟨1, by decide⟩))
            (if (gh.1.val + gh.2.val) % 2 = 0 then u₂ ⟨1, by decide⟩ else F3Data.neg (u₂ ⟨1, by decide⟩))
        split
        · rfl
        · exact m_neg_add (fieldAsKMod F3Data) _ _
    · exact deg0Complex_ne0_eq (finVecMod F3Data 2) hn _ _
  act_smul := fun gh n a u => by
    rcases dec_em (n = 0) with hn | hn
    · subst hn
      funext i
      rcases i with ⟨i, hi⟩
      match i, hi with
      | 0, _ => rfl
      | 1, _ =>
        change (if (gh.1.val + gh.2.val) % 2 = 0 then F3Data.mul a (u ⟨1, by decide⟩)
          else F3Data.neg (F3Data.mul a (u ⟨1, by decide⟩))) =
          F3Data.mul a (if (gh.1.val + gh.2.val) % 2 = 0 then u ⟨1, by decide⟩ else F3Data.neg (u ⟨1, by decide⟩))
        split
        · rfl
        · exact (f_mul_neg F3Data a _).symm
    · exact deg0Complex_ne0_eq (finVecMod F3Data 2) hn _ _
  act_d := fun gh n u => by
    rcases dec_em (n + 1 = 0) with hn1 | hn1
    · simp only [hn1, dite_true]
      have hd0 : (deg0Complex (finVecMod F3Data 2)).d n u = ((deg0Complex (finVecMod F3Data 2)).mod (n + 1)).zero := rfl
      rw [hd0, shift_zero]
      have h0 : (fun i : Fin 2 =>
          if i = ⟨0, by decide⟩ then (finVecMod F3Data 2).zero ⟨0, by decide⟩
          else if (gh.1.val + gh.2.val) % 2 = 0 then (finVecMod F3Data 2).zero ⟨1, by decide⟩
          else F3Data.neg ((finVecMod F3Data 2).zero ⟨1, by decide⟩)) = (finVecMod F3Data 2).zero := by
        funext i
        rcases i with ⟨i, hi⟩
        match i, hi with
        | 0, _ => rfl
        | 1, _ =>
          change (if (gh.1.val + gh.2.val) % 2 = 0 then F3Data.zero else F3Data.neg F3Data.zero) = F3Data.zero
          split <;> rfl
      change shift (C := fun d => ((deg0Complex (finVecMod F3Data 2)).mod d).Carrier) hn1.symm
        (fun i : Fin 2 =>
          if i = ⟨0, by decide⟩ then (finVecMod F3Data 2).zero ⟨0, by decide⟩
          else if (gh.1.val + gh.2.val) % 2 = 0 then (finVecMod F3Data 2).zero ⟨1, by decide⟩
          else F3Data.neg ((finVecMod F3Data 2).zero ⟨1, by decide⟩)) = _
      rw [h0]
      exact shift_zero (deg0Complex (finVecMod F3Data 2)).mod hn1.symm
    · exact deg0Complex_ne0_eq (finVecMod F3Data 2) hn1 _ _
  act_one := fun n u => by
    rcases dec_em (n = 0) with hn | hn
    · subst hn
      funext i
      rcases i with ⟨i, hi⟩
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
    · exact deg0Complex_ne0_eq (finVecMod F3Data 2) hn _ _
  act_mul := fun p q n u => by
    rcases dec_em (n = 0) with hn | hn
    · subst hn
      funext i
      rcases i with ⟨i, hi⟩
      match i, hi with
      | 0, _ => rfl
      | 1, _ =>
        change (if (((p.1.val + q.1.val) % 2) + ((p.2.val + q.2.val) % 2)) % 2 = 0
          then u ⟨1, by decide⟩ else F3Data.neg (u ⟨1, by decide⟩)) =
        (if (p.1.val + p.2.val) % 2 = 0 then
          (if (q.1.val + q.2.val) % 2 = 0 then u ⟨1, by decide⟩ else F3Data.neg (u ⟨1, by decide⟩))
         else F3Data.neg (if (q.1.val + q.2.val) % 2 = 0 then u ⟨1, by decide⟩ else F3Data.neg (u ⟨1, by decide⟩)))
        rcases dec_em ((p.1.val + p.2.val) % 2 = 0) with hp | hp <;> rcases dec_em ((q.1.val + q.2.val) % 2 = 0) with hq | hq
        · have hpq : ((p.1.val + q.1.val) % 2 + (p.2.val + q.2.val) % 2) % 2 = 0 := by omega
          rw [if_pos hpq, if_pos hp, if_pos hq]
        · have hpq : ((p.1.val + q.1.val) % 2 + (p.2.val + q.2.val) % 2) % 2 ≠ 0 := by omega
          rw [if_neg hpq, if_pos hp, if_neg hq]
        · have hpq : ((p.1.val + q.1.val) % 2 + (p.2.val + q.2.val) % 2) % 2 ≠ 0 := by omega
          rw [if_neg hpq, if_neg hp, if_pos hq]
        · have hpq : ((p.1.val + q.1.val) % 2 + (p.2.val + q.2.val) % 2) % 2 = 0 := by omega
          rw [if_pos hpq, if_neg hp, if_neg hq]
          exact (m_neg_neg (fieldAsKMod F3Data) _).symm
    · exact deg0Complex_ne0_eq (finVecMod F3Data 2) hn _ _

private def mkIsCounterexampleM :
    IsCounterexampleM (mkProdFinGroup Z2Group Z2Group)
      (mkIsProdFinGroup Z2Group Z2Group) mkCounterexampleM where
  deg0Equiv := Equiv.refl (Fin 2 → Fin 3)
  deg0_add := fun _ _ _ => rfl
  deg0_smul := fun _ _ _ => rfl
  deg0_act0 := fun _ _ => rfl
  deg0_act1 := fun _ _ => rfl

/-- Purely constructive dichotomy for `Fin d → Fin 3`: either a nonzero entry exists or all entries vanish. -/
private lemma decideAllZeroFin : ∀ {d : Nat} (f : Fin d → Fin 3),
    (∃ i : Fin d, f i ≠ F3Data.zero) ∨ (∀ i : Fin d, f i = F3Data.zero)
  | 0, _ => Or.inr (fun i => Fin.elim0 i)
  | n + 1, f =>
      if hlast : (f (Fin.last n)).val ≠ 0 then
        Or.inl ⟨Fin.last n, fun heq => hlast (congrArg Fin.val heq)⟩
      else
        match decideAllZeroFin (fun i : Fin n => f i.castSucc) with
        | Or.inl ⟨i₀, hi₀⟩ => Or.inl ⟨i₀.castSucc, hi₀⟩
        | Or.inr hall =>
            Or.inr (fun i => by
              rcases dec_em (i = Fin.last n) with heq | heq
              · subst heq; exact Fin.ext (by change (f (Fin.last n)).val = 0; omega)
              · have hlt : i.val < n := by
                  have h1 := i.isLt
                  have h2 : i.val ≠ n := fun hv => heq (Fin.ext hv)
                  omega
                exact hall ⟨i.val, hlt⟩)

private lemma finVec_exists_nonzero {a b : Nat} (T : Fin a → Fin b → Fin 3)
    (hne : T ≠ fun _ _ => F3Data.zero) :
    ∃ i j, T i j ≠ F3Data.zero := by
  let flat : Fin (a * b) → Fin 3 := fun idx =>
    let p := (finProdEquiv a b).symm idx
    T p.1 p.2
  rcases decideAllZeroFin flat with ⟨idx, hidx⟩ | hall
  · exact ⟨((finProdEquiv a b).symm idx).1, ((finProdEquiv a b).symm idx).2, hidx⟩
  · apply False.elim
    apply hne
    funext i j
    have h1 := hall (finProdEquiv a b (i, j))
    dsimp [flat] at h1
    rw [(finProdEquiv a b).symm_apply_apply] at h1
    exact h1

private lemma f3_mul_ne_zero {a b : F3Data.Carrier} (ha : a ≠ F3Data.zero) (hb : b ≠ F3Data.zero) :
    F3Data.mul a b ≠ F3Data.zero := by
  rcases a with ⟨a, ha'⟩; rcases b with ⟨b, hb'⟩
  have ha0 : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have hb0 : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases ha0 with rfl | rfl | rfl
  · exact False.elim (ha rfl)
  · rcases hb0 with rfl | rfl | rfl
    · exact False.elim (hb rfl)
    · intro h; have hv : (1 : Nat) = 0 := congrArg Fin.val h; cases hv
    · intro h; have hv : (2 : Nat) = 0 := congrArg Fin.val h; cases hv
  · rcases hb0 with rfl | rfl | rfl
    · exact False.elim (hb rfl)
    · intro h; have hv := congrArg Fin.val h; dsimp only [F3Data] at hv; omega
    · intro h; have hv := congrArg Fin.val h; dsimp only [F3Data] at hv; omega

private lemma f3_eq_zero_of_eq_neg {a : F3Data.Carrier} (h : a = F3Data.neg a) : a = F3Data.zero := by
  rcases a with ⟨a, ha'⟩
  have ha0 : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases ha0 with rfl | rfl | rfl
  · rfl
  · have hv : (1 : Nat) = 2 := congrArg Fin.val h; cases hv
  · have hv : (2 : Nat) = 1 := congrArg Fin.val h; cases hv

private lemma fieldFinSum_ite_eq_f3 {n : Nat} (j₀ : Fin n) (f : Fin n → F3Data.Carrier) :
    fieldFinSum F3Data (fun j => F3Data.mul (if j₀ = j then F3Data.one else F3Data.zero) (f j)) = f j₀ := by
  rw [fieldFinSum_eq_modFinSum F3Data]
  trans modFinSum (fieldAsKMod F3Data) (fun j => if j = j₀ then f j₀ else F3Data.zero)
  · apply modFinSum_congr (fieldAsKMod F3Data)
    intro j
    rcases dec_em (j = j₀) with hj | hj
    · subst hj
      simp only [ite_true]
      exact F3Data.one_mul (f j)
    · simp only [hj, Ne.symm hj, ite_false]
      exact f_zero_mul F3Data (f j)
  · exact modFinSum_ite_eq (fieldAsKMod F3Data) j₀ (f j₀)

private lemma fieldFinSum_f3_mul_left {n : Nat} (a : F3Data.Carrier) (f : Fin n → F3Data.Carrier) :
    fieldFinSum F3Data (fun i => F3Data.mul a (f i)) = F3Data.mul a (fieldFinSum F3Data f) := by
  rw [fieldFinSum_eq_modFinSum F3Data, fieldFinSum_eq_modFinSum F3Data f]
  exact modFinSum_smul (fieldAsKMod F3Data) a f

private lemma fieldFinSum_f3_mul_right {n : Nat} (a : F3Data.Carrier) (f : Fin n → F3Data.Carrier) :
    fieldFinSum F3Data (fun i => F3Data.mul (f i) a) = F3Data.mul (fieldFinSum F3Data f) a := by
  rw [fieldFinSum_eq_modFinSum F3Data, fieldFinSum_eq_modFinSum F3Data f]
  trans modFinSum (fieldAsKMod F3Data) (fun i => (fieldAsKMod F3Data).smul a (f i))
  · exact modFinSum_congr (fieldAsKMod F3Data) (fun i => F3Data.mul_comm _ _)
  · rw [modFinSum_smul (fieldAsKMod F3Data) a f]; exact F3Data.mul_comm _ _

private lemma part2_obstruction :
    ∃ (GH : FinGroup) (hGH : IsProdFinGroup Z2Group Z2Group GH)
      (M : GChainComplex F3Data GH) (hM : IsCounterexampleM GH hGH M),
      (let e0 := hM.deg0Equiv.symm (fun i => if i = ⟨0, by decide⟩ then F3Data.one else F3Data.zero)
       let e1 := hM.deg0Equiv.symm (fun i => if i = ⟨1, by decide⟩ then F3Data.one else F3Data.zero)
       let g10 := hGH.equiv.symm (⟨1, by decide⟩, ⟨0, by decide⟩)
       e0 ≠ e1 ∧ M.act g10 0 e0 = e0 ∧ M.act g10 0 e1 ≠ e1) ∧
      (∀ (X Y : FinGChainComplex F3Data Z2Group)
        (XY : GChainComplex F3Data GH),
        IsExtTensorDeg0 F3Data Z2Group Z2Group GH hGH X Y XY →
        GChainIso F3Data GH XY M → False) := by
  let GH := mkProdFinGroup Z2Group Z2Group
  let hGH := mkIsProdFinGroup Z2Group Z2Group
  let M := mkCounterexampleM
  let hM := mkIsCounterexampleM
  refine ⟨GH, hGH, M, hM, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro h
      have h0 : F3Data.one = F3Data.zero := congrFun h ⟨0, by decide⟩
      injection h0 with h'; cases h'
    · funext i
      rcases i with ⟨i, hi⟩
      match i, hi with
      | 0, _ => rfl
      | 1, _ =>
        change F3Data.neg F3Data.zero = F3Data.zero
        rfl
    · intro h
      have h1 : F3Data.neg F3Data.one = F3Data.one := congrFun h ⟨1, by decide⟩
      injection h1 with h'; cases h'
  · intro X Y XY hXY Φ
    let e0 : (M.complex.mod 0).Carrier := fun i => if i = ⟨0, by decide⟩ then F3Data.one else F3Data.zero
    let e1 : (M.complex.mod 0).Carrier := fun i => if i = ⟨1, by decide⟩ then F3Data.one else F3Data.zero
    let g10 : GH.Carrier := (⟨1, by decide⟩, ⟨0, by decide⟩)
    let g01 : GH.Carrier := (⟨0, by decide⟩, ⟨1, by decide⟩)
    -- Step 1: `Φ` preserves zero, neg, and `act` in degree 0
    have hΦ0 : Φ.toFun 0 (XY.complex.mod 0).zero = (M.complex.mod 0).zero := by
      apply m_add_left_cancel (M.complex.mod 0) (x := Φ.toFun 0 (XY.complex.mod 0).zero)
      rw [← Φ.map_add, (XY.complex.mod 0).zero_add, m_add_zero]
    have hΦneg : ∀ u, Φ.toFun 0 ((XY.complex.mod 0).neg u) = (M.complex.mod 0).neg (Φ.toFun 0 u) := by
      intro u
      apply m_neg_eq_of_add_eq_zero (M.complex.mod 0)
      rw [← Φ.map_add, m_add_right_neg, hΦ0]
    have hdeg0_zero : ∀ i j, hXY.deg0Equiv (XY.complex.mod 0).zero i j = F3Data.zero := by
      intro i j
      apply f_add_left_cancel F3Data (x := hXY.deg0Equiv (XY.complex.mod 0).zero i j)
      rw [← hXY.deg0_add, (XY.complex.mod 0).zero_add, f_add_zero]
    have hdeg0_neg : ∀ u i j,
        hXY.deg0Equiv ((XY.complex.mod 0).neg u) i j = F3Data.neg (hXY.deg0Equiv u i j) := by
      intro u i j
      apply m_neg_eq_of_add_eq_zero (fieldAsKMod F3Data)
      change F3Data.add (hXY.deg0Equiv u i j) (hXY.deg0Equiv ((XY.complex.mod 0).neg u) i j) = F3Data.zero
      rw [← hXY.deg0_add, m_add_right_neg, hdeg0_zero]
    -- Step 2: Action of `g10 = (1, 0)` and `g01 = (0, 1)` on `XY` in coordinates
    have hact10 : ∀ u i j,
        hXY.deg0Equiv (XY.act g10 0 u) i j =
          fieldFinSum F3Data (fun i' => F3Data.mul (X.actMat ⟨1, by decide⟩ 0 i i') (hXY.deg0Equiv u i' j)) := by
      intro u i j
      rw [hXY.deg0_act]
      rw [fieldFinSum_eq_modFinSum, fieldFinSum_eq_modFinSum]
      apply modFinSum_congr (fieldAsKMod F3Data)
      intro i'
      have hy1 : ∀ j', Y.actMat Z2Group.one 0 j j' = if j = j' then F3Data.one else F3Data.zero :=
        fun j' => Y.act_one 0 j j'
      change fieldFinSum F3Data (fun j' =>
        F3Data.mul (F3Data.mul (X.actMat ⟨1, by decide⟩ 0 i i') (Y.actMat Z2Group.one 0 j j'))
          (hXY.deg0Equiv u i' j')) = _
      have hpull : ∀ j',
          F3Data.mul (F3Data.mul (X.actMat ⟨1, by decide⟩ 0 i i') (Y.actMat Z2Group.one 0 j j'))
            (hXY.deg0Equiv u i' j') =
          F3Data.mul (X.actMat ⟨1, by decide⟩ 0 i i')
            (F3Data.mul (if j = j' then F3Data.one else F3Data.zero) (hXY.deg0Equiv u i' j')) := by
        intro j'; rw [hy1, F3Data.mul_assoc]
      rw [fieldFinSum_eq_modFinSum, modFinSum_congr (fieldAsKMod F3Data) hpull,
        ← fieldFinSum_eq_modFinSum, fieldFinSum_f3_mul_left, fieldFinSum_ite_eq_f3]
    have hact01 : ∀ u i j,
        hXY.deg0Equiv (XY.act g01 0 u) i j =
          fieldFinSum F3Data (fun j' => F3Data.mul (Y.actMat ⟨1, by decide⟩ 0 j j') (hXY.deg0Equiv u i j')) := by
      intro u i j
      rw [hXY.deg0_act]
      have hx1 : ∀ i', X.actMat Z2Group.one 0 i i' = if i = i' then F3Data.one else F3Data.zero :=
        fun i' => X.act_one 0 i i'
      have hpull : ∀ i',
          fieldFinSum F3Data (fun j' =>
            F3Data.mul (F3Data.mul (X.actMat Z2Group.one 0 i i') (Y.actMat ⟨1, by decide⟩ 0 j j'))
              (hXY.deg0Equiv u i' j')) =
          F3Data.mul (if i = i' then F3Data.one else F3Data.zero)
            (fieldFinSum F3Data (fun j' => F3Data.mul (Y.actMat ⟨1, by decide⟩ 0 j j') (hXY.deg0Equiv u i' j'))) := by
        intro i'
        rw [hx1, ← fieldFinSum_f3_mul_left]
        rw [fieldFinSum_eq_modFinSum, fieldFinSum_eq_modFinSum]
        exact modFinSum_congr (fieldAsKMod F3Data) (fun j' => F3Data.mul_assoc _ _ _)
      change fieldFinSum F3Data (fun i' =>
        fieldFinSum F3Data (fun j' =>
          F3Data.mul (F3Data.mul (X.actMat Z2Group.one 0 i i') (Y.actMat ⟨1, by decide⟩ 0 j j'))
            (hXY.deg0Equiv u i' j'))) = _
      rw [fieldFinSum_eq_modFinSum F3Data, modFinSum_congr (fieldAsKMod F3Data) hpull,
        ← fieldFinSum_eq_modFinSum F3Data, fieldFinSum_ite_eq_f3]
    -- Step 3: Extract nonzero `+1`-eigenvector `xPlus` of `X` from `u0 = Φ⁻¹(e0)`
    let u0 := Φ.invFun 0 e0
    let T0 := hXY.deg0Equiv u0
    have hu0_ne : T0 ≠ fun _ _ => F3Data.zero := by
      intro h0
      have hu0_zero : u0 = (XY.complex.mod 0).zero := by
        apply hXY.deg0Equiv.injective
        funext i j; rw [hdeg0_zero]; exact congrFun (congrFun h0 i) j
      have he0_zero : e0 = (M.complex.mod 0).zero := by
        rw [← Φ.right_inv 0 e0]; change Φ.toFun 0 u0 = _; rw [hu0_zero, hΦ0]
      have h0' : F3Data.one = F3Data.zero := congrFun he0_zero ⟨0, by decide⟩
      injection h0' with h''; cases h''
    have ⟨i0, j0, hT0_ne⟩ := finVec_exists_nonzero T0 hu0_ne
    have hu0_fix10 : XY.act g10 0 u0 = u0 := by
      have h1 : Φ.toFun 0 (XY.act g10 0 u0) = Φ.toFun 0 u0 := by
        rw [Φ.map_act, Φ.right_inv]
        funext i
        rcases i with ⟨i, hi⟩
        match i, hi with
        | 0, _ => rfl
        | 1, _ =>
          change F3Data.neg F3Data.zero = F3Data.zero
          rfl
      have h2 := congrArg (Φ.invFun 0) h1
      rw [Φ.left_inv, Φ.left_inv] at h2
      exact h2
    let xPlus : Fin (X.dim 0) → Fin 3 := fun i => T0 i j0
    have hxPlus_eig : ∀ i,
        fieldFinSum F3Data (fun i' => F3Data.mul (X.actMat ⟨1, by decide⟩ 0 i i') (xPlus i')) = xPlus i := by
      intro i
      have h := congrFun (congrFun (congrArg hXY.deg0Equiv hu0_fix10) i) j0
      rw [hact10] at h
      exact h
    -- Step 4: Extract nonzero `-1`-eigenvector `yMinus` of `Y` from `u1 = Φ⁻¹(e1)`
    let u1 := Φ.invFun 0 e1
    let T1 := hXY.deg0Equiv u1
    have hu1_ne : T1 ≠ fun _ _ => F3Data.zero := by
      intro h0
      have hu1_zero : u1 = (XY.complex.mod 0).zero := by
        apply hXY.deg0Equiv.injective
        funext i j; rw [hdeg0_zero]; exact congrFun (congrFun h0 i) j
      have he1_zero : e1 = (M.complex.mod 0).zero := by
        rw [← Φ.right_inv 0 e1]; change Φ.toFun 0 u1 = _; rw [hu1_zero, hΦ0]
      have h1' : F3Data.one = F3Data.zero := congrFun he1_zero ⟨1, by decide⟩
      injection h1' with h''; cases h''
    have ⟨i1, j1, hT1_ne⟩ := finVec_exists_nonzero T1 hu1_ne
    have hu1_neg01 : XY.act g01 0 u1 = (XY.complex.mod 0).neg u1 := by
      have h1 : Φ.toFun 0 (XY.act g01 0 u1) = Φ.toFun 0 ((XY.complex.mod 0).neg u1) := by
        rw [Φ.map_act, hΦneg, Φ.right_inv]
        funext i
        rcases i with ⟨i, hi⟩
        match i, hi with
        | 0, _ =>
          change F3Data.zero = F3Data.neg F3Data.zero
          rfl
        | 1, _ => rfl
      have h2 := congrArg (Φ.invFun 0) h1
      rw [Φ.left_inv, Φ.left_inv] at h2
      exact h2
    let yMinus : Fin (Y.dim 0) → Fin 3 := fun j => T1 i1 j
    have hyMinus_eig : ∀ j,
        fieldFinSum F3Data (fun j' => F3Data.mul (Y.actMat ⟨1, by decide⟩ 0 j j') (yMinus j')) =
          F3Data.neg (yMinus j) := by
      intro j
      have h := congrFun (congrFun (congrArg hXY.deg0Equiv hu1_neg01) i1) j
      rw [hact01, hdeg0_neg] at h
      exact h
    -- Step 5: Form rank-1 `(+, -)` eigenvector `S = xPlus ⊗ yMinus ≠ 0`
    let S : (XY.complex.mod 0).Carrier :=
      hXY.deg0Equiv.symm (fun i j => F3Data.mul (xPlus i) (yMinus j))
    have hS_ne : S ≠ (XY.complex.mod 0).zero := by
      intro h0
      have h := congrFun (congrFun (congrArg hXY.deg0Equiv h0) i0) j1
      rw [hXY.deg0Equiv.apply_symm_apply, hdeg0_zero] at h
      exact f3_mul_ne_zero hT0_ne hT1_ne h
    have hS_fix10 : XY.act g10 0 S = S := by
      apply hXY.deg0Equiv.injective
      funext i j
      rw [hact10]
      have hsimp : ∀ i',
          F3Data.mul (X.actMat ⟨1, by decide⟩ 0 i i') (hXY.deg0Equiv S i' j) =
            F3Data.mul (F3Data.mul (X.actMat ⟨1, by decide⟩ 0 i i') (xPlus i')) (yMinus j) := by
        intro i'
        dsimp [S]; rw [hXY.deg0Equiv.apply_symm_apply, F3Data.mul_assoc]
      rw [fieldFinSum_eq_modFinSum, modFinSum_congr (fieldAsKMod F3Data) hsimp,
        ← fieldFinSum_eq_modFinSum, fieldFinSum_f3_mul_right, hxPlus_eig]
      dsimp [S]; rw [hXY.deg0Equiv.apply_symm_apply]
    have hS_neg01 : XY.act g01 0 S = (XY.complex.mod 0).neg S := by
      apply hXY.deg0Equiv.injective
      funext i j
      rw [hact01, hdeg0_neg]
      have hsimp : ∀ j',
          F3Data.mul (Y.actMat ⟨1, by decide⟩ 0 j j') (hXY.deg0Equiv S i j') =
            F3Data.mul (xPlus i) (F3Data.mul (Y.actMat ⟨1, by decide⟩ 0 j j') (yMinus j')) := by
        intro j'
        dsimp [S]; rw [hXY.deg0Equiv.apply_symm_apply, ← F3Data.mul_assoc,
          F3Data.mul_comm _ (hXY.deg0Equiv u0 i j0), F3Data.mul_assoc]
      rw [fieldFinSum_eq_modFinSum, modFinSum_congr (fieldAsKMod F3Data) hsimp,
        ← fieldFinSum_eq_modFinSum, fieldFinSum_f3_mul_left, hyMinus_eig, f_mul_neg]
      dsimp [S]; rw [hXY.deg0Equiv.apply_symm_apply]
    -- Step 6: Map `S` to `w = Φ(S) ∈ M_0`; `M_0` has zero `(+, -)` eigenspace, contradiction!
    let w := Φ.toFun 0 S
    have hw10 : M.act g10 0 w = w := by
      change M.act g10 0 (Φ.toFun 0 S) = Φ.toFun 0 S
      rw [← Φ.map_act, hS_fix10]
    have hw01 : M.act g01 0 w = (M.complex.mod 0).neg w := by
      change M.act g01 0 (Φ.toFun 0 S) = (M.complex.mod 0).neg (Φ.toFun 0 S)
      rw [← Φ.map_act, hS_neg01, hΦneg]
    have hw0 : w ⟨0, by decide⟩ = F3Data.zero :=
      f3_eq_zero_of_eq_neg (congrFun hw01 ⟨0, by decide⟩)
    have hw1 : w ⟨1, by decide⟩ = F3Data.zero :=
      f3_eq_zero_of_eq_neg (congrFun hw10 ⟨1, by decide⟩).symm
    have hw_zero : w = (M.complex.mod 0).zero := by
      funext i
      rcases i with ⟨i, hi⟩
      match i, hi with
      | 0, _ => exact hw0
      | 1, _ => exact hw1
    have hS_zero : S = (XY.complex.mod 0).zero := by
      have h1 := congrArg (Φ.invFun 0) (hw_zero.trans hΦ0.symm)
      rw [Φ.left_inv, Φ.left_inv] at h1
      exact h1
    exact hS_ne hS_zero

private theorem main_proved : type_of% @OMA.S_mo_309375.main :=
  ⟨part1_affirmative, part2_obstruction⟩

end OMA.P_mo_309375

theorem OMA.solution : type_of% @OMA.S_mo_309375.main :=
  OMA.P_mo_309375.main_proved
