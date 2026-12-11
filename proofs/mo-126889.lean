import OMAStatements.S_mo_126889

open OMA.S_mo_126889

namespace OMA.P_mo_126889

section FieldLemmas

lemma add_zero (F : GaloisField) (a : F.El) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

lemma add_right_neg (F : GaloisField) (a : F.El) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

lemma add_left_cancel (F : GaloisField) {a b c : F.El}
    (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

lemma mul_one (F : GaloisField) (a : F.El) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

lemma right_distrib (F : GaloisField) (a b c : F.El) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

lemma zero_mul (F : GaloisField) (a : F.El) : F.mul F.zero a = F.zero := by
  have h : F.add (F.mul F.zero a) (F.mul F.zero a) = F.add (F.mul F.zero a) F.zero := by
    rw [← right_distrib, F.zero_add, add_zero]
  exact add_left_cancel F h

lemma mul_zero (F : GaloisField) (a : F.El) : F.mul a F.zero = F.zero := by
  rw [F.mul_comm, zero_mul]

lemma inv_mul_cancel (F : GaloisField) {a : F.El} (ha : a ≠ F.zero) :
    F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel ha]

lemma one_ne_zero (F : GaloisField) : F.one ≠ F.zero :=
  F.zero_ne_one.symm

lemma mul_ne_zero (F : GaloisField) {a b : F.El} (ha : a ≠ F.zero) (hb : b ≠ F.zero) :
    F.mul a b ≠ F.zero := by
  intro hab
  have h1 : F.mul (F.mul a b) (F.inv b) = F.mul F.zero (F.inv b) :=
    congrArg (fun x => F.mul x (F.inv b)) hab
  rw [F.mul_assoc, F.mul_inv_cancel hb, mul_one, zero_mul] at h1
  exact ha h1

lemma inv_ne_zero (F : GaloisField) {a : F.El} (ha : a ≠ F.zero) :
    F.inv a ≠ F.zero := by
  intro hi
  have h1 : F.mul a (F.inv a) = F.one := F.mul_inv_cancel ha
  rw [hi, mul_zero] at h1
  exact F.zero_ne_one h1

lemma act_ne_zero (F : GaloisField) (g : F.G) {a : F.El} (ha : a ≠ F.zero) :
    F.act g a ≠ F.zero := by
  intro hga
  have h1 : F.act g (F.mul a (F.inv a)) = F.act g F.one :=
    congrArg (F.act g) (F.mul_inv_cancel ha)
  rw [F.act_mul_el, hga, zero_mul, F.act_one_el] at h1
  exact F.zero_ne_one h1

end FieldLemmas

section FinSumLemmas

lemma finSum_zero (F : GaloisField) :
    ∀ {n : Nat}, finSum F (fun _ : Fin n => F.zero) = F.zero
  | 0 => rfl
  | n + 1 => by
    simp only [finSum]
    rw [finSum_zero F (n := n), add_zero]

lemma finSum_add (F : GaloisField) :
    ∀ {n : Nat} (f g : Fin n → F.El),
      finSum F (fun i => F.add (f i) (g i)) = F.add (finSum F f) (finSum F g)
  | 0, _, _ => (F.zero_add F.zero).symm
  | n + 1, f, g => by
    simp only [finSum]
    rw [finSum_add F (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [F.add_assoc, F.add_assoc]
    congr 1
    rw [← F.add_assoc, F.add_comm (finSum F (fun i => g i.castSucc)), F.add_assoc]

lemma finSum_mul_left (F : GaloisField) :
    ∀ {n : Nat} (c : F.El) (f : Fin n → F.El),
      finSum F (fun i => F.mul c (f i)) = F.mul c (finSum F f)
  | 0, c, _ => (mul_zero F c).symm
  | n + 1, c, f => by
    simp only [finSum]
    rw [finSum_mul_left F c (fun i => f i.castSucc), F.left_distrib]

lemma finSum_mul_right (F : GaloisField) {n : Nat} (f : Fin n → F.El) (c : F.El) :
    finSum F (fun i => F.mul (f i) c) = F.mul (finSum F f) c := by
  have h1 : (fun i => F.mul (f i) c) = (fun i => F.mul c (f i)) := by
    funext i; exact F.mul_comm (f i) c
  rw [h1, finSum_mul_left, F.mul_comm]

lemma finSum_comm (F : GaloisField) :
    ∀ {m n : Nat} (f : Fin m → Fin n → F.El),
      finSum F (fun i => finSum F (fun j => f i j)) =
      finSum F (fun j => finSum F (fun i => f i j))
  | 0, n, _ => by
    simp only [finSum]
    exact (finSum_zero F (n := n)).symm
  | m + 1, n, f => by
    simp only [finSum]
    rw [finSum_comm F (fun i j => f i.castSucc j)]
    rw [← finSum_add]

lemma finSum_ite_eq (F : GaloisField) :
    ∀ {n : Nat} (i0 : Fin n) (f : Fin n → F.El),
      finSum F (fun i => if i = i0 then f i else F.zero) = f i0
  | 0, i0, _ => Fin.elim0 i0
  | n + 1, i0, f => by
    simp only [finSum]
    by_cases h : i0.val < n
    · let j0 : Fin n := ⟨i0.val, h⟩
      have hj0 : j0.castSucc = i0 := Fin.ext rfl
      have hne : Fin.last n ≠ i0 := by
        intro heq
        have hv := congrArg Fin.val heq
        simp only [Fin.val_last] at hv
        omega
      have hcast : ∀ i : Fin n,
          (if i.castSucc = i0 then f i.castSucc else F.zero) =
          (if i = j0 then f i.castSucc else F.zero) := by
        intro i
        by_cases hi : i = j0
        · subst hi; simp [hj0]
        · have hic : i.castSucc ≠ i0 := by
            intro heq
            apply hi
            exact Fin.ext (by simpa [j0] using congrArg Fin.val heq)
          simp [hi, hic]
      have hfun : (fun i : Fin n => if i.castSucc = i0 then f i.castSucc else F.zero) =
          (fun i : Fin n => if i = j0 then f i.castSucc else F.zero) :=
        funext hcast
      rw [hfun, finSum_ite_eq F j0 (fun i => f i.castSucc)]
      simp [hne, add_zero, hj0]
    · have hi0 : i0 = Fin.last n := by
        apply Fin.ext
        simp only [Fin.val_last]
        have := i0.isLt
        omega
      have hfun : (fun i : Fin n => if i.castSucc = i0 then f i.castSucc else F.zero) =
          (fun _ : Fin n => F.zero) := by
        funext i
        have hic : i.castSucc ≠ i0 := by
          intro heq
          have hv := congrArg Fin.val heq
          rw [hi0] at hv
          simp only [Fin.val_castSucc, Fin.val_last] at hv
          have := i.isLt
          omega
        simp [hic]
      rw [hfun, finSum_zero F]
      simp [hi0, F.zero_add]

lemma act_finSum (F : GaloisField) (g : F.G) :
    ∀ {n : Nat} (f : Fin n → F.El),
      F.act g (finSum F f) = finSum F (fun i => F.act g (f i))
  | 0, _ => F.act_zero g
  | n + 1, f => by
    simp only [finSum]
    rw [F.act_add, act_finSum F g (fun i => f i.castSucc)]

end FinSumLemmas

section SumLawsSec

structure SumLaws (F : GaloisField) (I : Type) [hI : FinIdx I] where
  sum_zero : FinIdx.sum F (fun _ : I => F.zero) = F.zero
  sum_add : ∀ f g : I → F.El,
    FinIdx.sum F (fun i => F.add (f i) (g i)) = F.add (FinIdx.sum F f) (FinIdx.sum F g)
  sum_mul_left : ∀ c : F.El, ∀ f : I → F.El,
    FinIdx.sum F (fun i => F.mul c (f i)) = F.mul c (FinIdx.sum F f)
  sum_comm : ∀ f : I → I → F.El,
    FinIdx.sum F (fun i => FinIdx.sum F (fun j => f i j)) =
    FinIdx.sum F (fun j => FinIdx.sum F (fun i => f i j))
  sum_ite_eq : ∀ (i0 : I) (f : I → F.El),
    @FinIdx.sum I hI F (fun i => @ite F.El (i = i0) (hI.decEq i i0) (f i) F.zero) = f i0
  act_sum : ∀ (g : F.G) (f : I → F.El),
    F.act g (FinIdx.sum F f) = FinIdx.sum F (fun i => F.act g (f i))

def sumLawsFin (F : GaloisField) (n : Nat) : SumLaws F (Fin n) where
  sum_zero := finSum_zero F
  sum_add := finSum_add F
  sum_mul_left := finSum_mul_left F
  sum_comm := finSum_comm F
  sum_ite_eq := fun i0 f => by
    change finSum F (fun i => if i = i0 then f i else F.zero) = f i0
    exact finSum_ite_eq F i0 f
  act_sum := fun g f => act_finSum F g f

lemma finSumProd_zero (F : GaloisField) (m n : Nat) :
    finSumProd F (fun _ : Fin m × Fin n => F.zero) = F.zero := by
  simp only [finSumProd]
  have h : (fun _ : Fin m => finSum F (fun _ : Fin n => F.zero)) = (fun _ : Fin m => F.zero) := by
    funext _; exact finSum_zero F
  rw [h, finSum_zero F]

lemma finSumProd_add (F : GaloisField) (m n : Nat) (f g : Fin m × Fin n → F.El) :
    finSumProd F (fun p => F.add (f p) (g p)) =
    F.add (finSumProd F f) (finSumProd F g) := by
  simp only [finSumProd]
  have h : (fun i : Fin m => finSum F (fun j : Fin n => F.add (f (i, j)) (g (i, j)))) =
      (fun i : Fin m => F.add (finSum F (fun j => f (i, j))) (finSum F (fun j => g (i, j)))) := by
    funext i; exact finSum_add F (fun j => f (i, j)) (fun j => g (i, j))
  rw [h, finSum_add F]

lemma finSumProd_mul_left (F : GaloisField) (m n : Nat) (c : F.El) (f : Fin m × Fin n → F.El) :
    finSumProd F (fun p => F.mul c (f p)) = F.mul c (finSumProd F f) := by
  simp only [finSumProd]
  have h : (fun i : Fin m => finSum F (fun j : Fin n => F.mul c (f (i, j)))) =
      (fun i : Fin m => F.mul c (finSum F (fun j => f (i, j)))) := by
    funext i; exact finSum_mul_left F c (fun j => f (i, j))
  rw [h, finSum_mul_left F]

lemma finSumProd_comm (F : GaloisField) (m n : Nat) (f : Fin m × Fin n → Fin m × Fin n → F.El) :
    finSumProd F (fun p => finSumProd F (fun q => f p q)) =
    finSumProd F (fun q => finSumProd F (fun p => f p q)) := by
  simp only [finSumProd]
  have h1 : (fun i1 : Fin m => finSum F (fun j1 : Fin n =>
      finSum F (fun i2 : Fin m => finSum F (fun j2 : Fin n => f (i1, j1) (i2, j2))))) =
      (fun i1 : Fin m => finSum F (fun i2 : Fin m =>
      finSum F (fun j1 : Fin n => finSum F (fun j2 : Fin n => f (i1, j1) (i2, j2))))) := by
    funext i1
    exact finSum_comm F (fun j1 i2 => finSum F (fun j2 => f (i1, j1) (i2, j2)))
  rw [h1, finSum_comm F]
  apply congrArg (finSum F)
  funext i2
  have h2 : (fun i1 : Fin m => finSum F (fun j1 : Fin n => finSum F (fun j2 : Fin n => f (i1, j1) (i2, j2)))) =
      (fun i1 : Fin m => finSum F (fun j2 : Fin n => finSum F (fun j1 : Fin n => f (i1, j1) (i2, j2)))) := by
    funext i1
    exact finSum_comm F (fun j1 j2 => f (i1, j1) (i2, j2))
  rw [h2, finSum_comm F]

lemma finSumProd_ite_eq (F : GaloisField) (m n : Nat) (p0 : Fin m × Fin n) (f : Fin m × Fin n → F.El) :
    finSumProd F (fun p => if p = p0 then f p else F.zero) = f p0 := by
  simp only [finSumProd]
  have h : (fun i : Fin m => finSum F (fun j : Fin n => if (i, j) = p0 then f (i, j) else F.zero)) =
      (fun i : Fin m => if i = p0.1 then f (i, p0.2) else F.zero) := by
    funext i
    by_cases hi : i = p0.1
    · have hinner : (fun j : Fin n => if (i, j) = p0 then f (i, j) else F.zero) =
          (fun j : Fin n => if j = p0.2 then f (i, j) else F.zero) := by
        funext j
        by_cases hj : j = p0.2
        · have hp : (i, j) = p0 := Prod.ext hi hj
          rw [if_pos hp, if_pos hj]
        · have hp : (i, j) ≠ p0 := fun heq => hj (congrArg Prod.snd heq)
          rw [if_neg hp, if_neg hj]
      rw [hinner, finSum_ite_eq F p0.2 (fun j => f (i, j))]
      simp [hi]
    · have hinner : (fun j : Fin n => if (i, j) = p0 then f (i, j) else F.zero) =
          (fun _ : Fin n => F.zero) := by
        funext j
        have hp : (i, j) ≠ p0 := fun heq => hi (congrArg Prod.fst heq)
        simp [hp]
      rw [hinner, finSum_zero F]
      simp [hi]
  rw [h, finSum_ite_eq F p0.1 (fun i => f (i, p0.2))]

lemma act_finSumProd (F : GaloisField) (m n : Nat) (g : F.G) (f : Fin m × Fin n → F.El) :
    F.act g (finSumProd F f) = finSumProd F (fun p => F.act g (f p)) := by
  simp only [finSumProd]
  rw [act_finSum]
  apply congrArg (finSum F)
  funext i
  exact act_finSum F g (fun j => f (i, j))

def sumLawsProd (F : GaloisField) (m n : Nat) : SumLaws F (Fin m × Fin n) where
  sum_zero := finSumProd_zero F m n
  sum_add := finSumProd_add F m n
  sum_mul_left := finSumProd_mul_left F m n
  sum_comm := finSumProd_comm F m n
  sum_ite_eq := fun p0 f => by
    change finSumProd F (fun p => if p = p0 then f p else F.zero) = f p0
    exact finSumProd_ite_eq F m n p0 f
  act_sum := act_finSumProd F m n

end SumLawsSec

section MatVecAlgebra

def smulVec (F : GaloisField) {I : Type} (c : F.El) (v : I → F.El) : I → F.El :=
  fun i => F.mul c (v i)

def matVec (F : GaloisField) {I : Type} [FinIdx I] (A : Mat F I) (v : I → F.El) : I → F.El :=
  fun i => FinIdx.sum F (fun j => F.mul (A i j) (v j))

def galActVec (F : GaloisField) {I : Type} (g : F.G) (v : I → F.El) : I → F.El :=
  fun i => F.act g (v i)

lemma sum_mul_right {F : GaloisField} {I : Type} [FinIdx I] (L : SumLaws F I)
    (f : I → F.El) (c : F.El) :
    FinIdx.sum F (fun i => F.mul (f i) c) = F.mul (FinIdx.sum F f) c := by
  have h : (fun i => F.mul (f i) c) = (fun i => F.mul c (f i)) := by
    funext i; exact F.mul_comm (f i) c
  rw [h, L.sum_mul_left, F.mul_comm]

lemma sum_ite_eq_right {F : GaloisField} {I : Type} [hI : FinIdx I] (L : SumLaws F I)
    (i0 : I) (f : I → F.El) :
    @FinIdx.sum I hI F (fun i => @ite F.El (i0 = i) (hI.decEq i0 i) (f i) F.zero) = f i0 := by
  have h : (fun i => @ite F.El (i0 = i) (hI.decEq i0 i) (f i) F.zero) =
      (fun i => @ite F.El (i = i0) (hI.decEq i i0) (f i) F.zero) := by
    funext i
    by_cases h1 : i = i0
    · subst h1; simp
    · have h2 : i0 ≠ i := fun heq => h1 heq.symm
      simp [h1, h2]
  rw [h]
  exact L.sum_ite_eq i0 f

lemma matMul_assoc {F : GaloisField} {I : Type} [FinIdx I] (L : SumLaws F I)
    (A B C : Mat F I) :
    matMul F (matMul F A B) C = matMul F A (matMul F B C) := by
  funext i j
  simp only [matMul]
  have h1 : (fun k => F.mul (FinIdx.sum F (fun l => F.mul (A i l) (B l k))) (C k j)) =
      (fun k => FinIdx.sum F (fun l => F.mul (A i l) (F.mul (B l k) (C k j)))) := by
    funext k
    rw [← sum_mul_right L]
    congr 1
    funext l
    exact F.mul_assoc (A i l) (B l k) (C k j)
  rw [h1, L.sum_comm]
  congr 1
  funext l
  rw [L.sum_mul_left]

lemma matMul_id_left {F : GaloisField} {I : Type} [hI : FinIdx I] (L : SumLaws F I)
    (A : Mat F I) : matMul F (matId F I) A = A := by
  funext i j
  simp only [matMul, matId]
  have h : (fun k => F.mul (@ite F.El (i = k) (hI.decEq i k) F.one F.zero) (A k j)) =
      (fun k => @ite F.El (i = k) (hI.decEq i k) (A k j) F.zero) := by
    funext k
    by_cases hk : i = k
    · simp [hk, F.one_mul]
    · simp [hk, zero_mul]
  rw [h, sum_ite_eq_right L i (fun k => A k j)]

lemma matMul_id_right {F : GaloisField} {I : Type} [hI : FinIdx I] (L : SumLaws F I)
    (A : Mat F I) : matMul F A (matId F I) = A := by
  funext i j
  simp only [matMul, matId]
  have h : (fun k => F.mul (A i k) (@ite F.El (k = j) (hI.decEq k j) F.one F.zero)) =
      (fun k => @ite F.El (k = j) (hI.decEq k j) (A i k) F.zero) := by
    funext k
    by_cases hk : k = j
    · simp [hk, mul_one]
    · simp [hk, mul_zero]
  rw [h, L.sum_ite_eq j (fun k => A i k)]

lemma smulMat_matMul {F : GaloisField} {I : Type} [FinIdx I] (L : SumLaws F I)
    (c : F.El) (A B : Mat F I) :
    matMul F (smulMat F c A) B = smulMat F c (matMul F A B) := by
  funext i j
  simp only [matMul, smulMat]
  have h : (fun k => F.mul (F.mul c (A i k)) (B k j)) =
      (fun k => F.mul c (F.mul (A i k) (B k j))) := by
    funext k; exact F.mul_assoc c (A i k) (B k j)
  rw [h, L.sum_mul_left]

lemma matMul_smulMat {F : GaloisField} {I : Type} [FinIdx I] (L : SumLaws F I)
    (c : F.El) (A B : Mat F I) :
    matMul F A (smulMat F c B) = smulMat F c (matMul F A B) := by
  funext i j
  simp only [matMul, smulMat]
  have h : (fun k => F.mul (A i k) (F.mul c (B k j))) =
      (fun k => F.mul c (F.mul (A i k) (B k j))) := by
    funext k
    rw [← F.mul_assoc, F.mul_comm (A i k) c, F.mul_assoc]
  rw [h, L.sum_mul_left]

lemma smulMat_smulMat (F : GaloisField) {I : Type} (a b : F.El) (A : Mat F I) :
    smulMat F a (smulMat F b A) = smulMat F (F.mul a b) A := by
  funext i j
  simp only [smulMat]
  exact (F.mul_assoc a b (A i j)).symm

lemma galActMat_one (F : GaloisField) {I : Type} (A : Mat F I) :
    galActMat F F.gOne A = A := by
  funext i j
  exact F.act_one (A i j)

lemma galActMat_mul (F : GaloisField) {I : Type} (g h : F.G) (A : Mat F I) :
    galActMat F (F.gMul g h) A = galActMat F g (galActMat F h A) := by
  funext i j
  exact F.act_mul g h (A i j)

lemma galActMat_smulMat (F : GaloisField) {I : Type} (g : F.G) (c : F.El) (A : Mat F I) :
    galActMat F g (smulMat F c A) = smulMat F (F.act g c) (galActMat F g A) := by
  funext i j
  exact F.act_mul_el g c (A i j)

lemma galActMat_matMul {F : GaloisField} {I : Type} [FinIdx I] (L : SumLaws F I)
    (g : F.G) (A B : Mat F I) :
    galActMat F g (matMul F A B) = matMul F (galActMat F g A) (galActMat F g B) := by
  funext i j
  simp only [galActMat, matMul]
  rw [L.act_sum]
  congr 1
  funext k
  exact F.act_mul_el g (A i k) (B k j)

lemma matVec_assoc {F : GaloisField} {I : Type} [FinIdx I] (L : SumLaws F I)
    (A B : Mat F I) (v : I → F.El) :
    matVec F (matMul F A B) v = matVec F A (matVec F B v) := by
  funext i
  simp only [matVec, matMul]
  have h : (fun j => F.mul (FinIdx.sum F (fun k => F.mul (A i k) (B k j))) (v j)) =
      (fun j => FinIdx.sum F (fun k => F.mul (A i k) (F.mul (B k j) (v j)))) := by
    funext j
    rw [← sum_mul_right L]
    congr 1
    funext k
    exact F.mul_assoc (A i k) (B k j) (v j)
  rw [h, L.sum_comm]
  congr 1
  funext k
  rw [L.sum_mul_left]

lemma matVec_id {F : GaloisField} {I : Type} [hI : FinIdx I] (L : SumLaws F I)
    (v : I → F.El) : matVec F (matId F I) v = v := by
  funext i
  simp only [matVec, matId]
  have h : (fun j => F.mul (@ite F.El (i = j) (hI.decEq i j) F.one F.zero) (v j)) =
      (fun j => @ite F.El (i = j) (hI.decEq i j) (v j) F.zero) := by
    funext j
    by_cases hj : i = j
    · simp [hj, F.one_mul]
    · simp [hj, zero_mul]
  rw [h, sum_ite_eq_right L i v]

lemma matVec_smulMat {F : GaloisField} {I : Type} [FinIdx I] (L : SumLaws F I)
    (c : F.El) (A : Mat F I) (v : I → F.El) :
    matVec F (smulMat F c A) v = smulVec F c (matVec F A v) := by
  funext i
  simp only [matVec, smulMat, smulVec]
  have h : (fun j => F.mul (F.mul c (A i j)) (v j)) =
      (fun j => F.mul c (F.mul (A i j) (v j))) := by
    funext j; exact F.mul_assoc c (A i j) (v j)
  rw [h, L.sum_mul_left]

lemma matVec_smulVec {F : GaloisField} {I : Type} [FinIdx I] (L : SumLaws F I)
    (A : Mat F I) (c : F.El) (v : I → F.El) :
    matVec F A (smulVec F c v) = smulVec F c (matVec F A v) := by
  funext i
  simp only [matVec, smulVec]
  have h : (fun j => F.mul (A i j) (F.mul c (v j))) =
      (fun j => F.mul c (F.mul (A i j) (v j))) := by
    funext j
    rw [← F.mul_assoc, F.mul_comm (A i j) c, F.mul_assoc]
  rw [h, L.sum_mul_left]

lemma matVec_add {F : GaloisField} {I : Type} [FinIdx I] (L : SumLaws F I)
    (A : Mat F I) (v w : I → F.El) :
    matVec F A (fun i => F.add (v i) (w i)) =
    (fun i => F.add (matVec F A v i) (matVec F A w i)) := by
  funext i
  simp only [matVec]
  have h : (fun j => F.mul (A i j) (F.add (v j) (w j))) =
      (fun j => F.add (F.mul (A i j) (v j)) (F.mul (A i j) (w j))) := by
    funext j; exact F.left_distrib (A i j) (v j) (w j)
  rw [h, L.sum_add]

lemma matVec_zero {F : GaloisField} {I : Type} [FinIdx I] (L : SumLaws F I)
    (A : Mat F I) : matVec F A (fun _ => F.zero) = (fun _ => F.zero) := by
  funext i
  simp only [matVec]
  have h : (fun j => F.mul (A i j) F.zero) = (fun _ => F.zero) := by
    funext j; exact mul_zero F (A i j)
  rw [h, L.sum_zero]

lemma galActVec_one (F : GaloisField) {I : Type} (v : I → F.El) :
    galActVec F F.gOne v = v := by
  funext i
  exact F.act_one (v i)

lemma galActVec_mul (F : GaloisField) {I : Type} (g h : F.G) (v : I → F.El) :
    galActVec F (F.gMul g h) v = galActVec F g (galActVec F h v) := by
  funext i
  exact F.act_mul g h (v i)

lemma galActVec_smulVec (F : GaloisField) {I : Type} (g : F.G) (c : F.El) (v : I → F.El) :
    galActVec F g (smulVec F c v) = smulVec F (F.act g c) (galActVec F g v) := by
  funext i
  exact F.act_mul_el g c (v i)

lemma matVec_galAct {F : GaloisField} {I : Type} [FinIdx I] (L : SumLaws F I)
    (g : F.G) (A : Mat F I) (v : I → F.El) :
    matVec F (galActMat F g A) (galActVec F g v) = galActVec F g (matVec F A v) := by
  funext i
  simp only [matVec, galActMat, galActVec]
  rw [L.act_sum]
  congr 1
  funext j
  exact (F.act_mul_el g (A i j) (v j)).symm

lemma matVec_nonzero {F : GaloisField} {I : Type} [FinIdx I] (L : SumLaws F I)
    (A : GLMat F I) {v : I → F.El} (hv : ∃ i : I, v i ≠ F.zero) :
    ∃ i : I, matVec F A.mat v i ≠ F.zero := by
  rcases hv with ⟨i0, hi0⟩
  by_cases h : ∃ i : I, matVec F A.mat v i ≠ F.zero
  · exact h
  · exfalso
    have hz : matVec F A.mat v = (fun _ => F.zero) := by
      funext i
      exact Classical.byContradiction (fun hne => h ⟨i, hne⟩)
    have hv0 : v = (fun _ => F.zero) := by
      calc
        v = matVec F (matId F I) v := (matVec_id L v).symm
        _ = matVec F (matMul F A.inv A.mat) v := by rw [A.inv_mul]
        _ = matVec F A.inv (matVec F A.mat v) := matVec_assoc L A.inv A.mat v
        _ = matVec F A.inv (fun _ => F.zero) := by rw [hz]
        _ = (fun _ => F.zero) := matVec_zero L A.inv
    have hcontra := congrFun hv0 i0
    exact hi0 hcontra

end MatVecAlgebra

section ProjectiveSpace

lemma projRel_refl (F : GaloisField) (I : Type) (v : NZVec F I) : ProjRel F I v v :=
  ⟨F.one, one_ne_zero F, fun i => (F.one_mul (v.val i)).symm⟩

lemma projRel_symm (F : GaloisField) (I : Type) {v w : NZVec F I}
    (h : ProjRel F I v w) : ProjRel F I w v := by
  rcases h with ⟨c, hc, hvw⟩
  refine ⟨F.inv c, inv_ne_zero F hc, ?_⟩
  intro i
  rw [hvw i, ← F.mul_assoc, inv_mul_cancel F hc, F.one_mul]

lemma projRel_trans (F : GaloisField) (I : Type) {u v w : NZVec F I}
    (h1 : ProjRel F I u v) (h2 : ProjRel F I v w) : ProjRel F I u w := by
  rcases h1 with ⟨c1, hc1, huv⟩
  rcases h2 with ⟨c2, hc2, hvw⟩
  refine ⟨F.mul c2 c1, mul_ne_zero F hc2 hc1, ?_⟩
  intro i
  rw [hvw i, huv i, F.mul_assoc]

lemma projSpace_eq_iff (F : GaloisField) (I : Type) {v w : NZVec F I} :
    Quot.mk (ProjRel F I) v = Quot.mk (ProjRel F I) w ↔ ProjRel F I v w := by
  constructor
  · intro h
    let P : ProjSpace F I → Prop :=
      Quot.lift (fun u => ProjRel F I v u) (fun u1 u2 hu =>
        propext ⟨fun h1 => projRel_trans F I h1 hu,
                 fun h2 => projRel_trans F I h2 (projRel_symm F I hu)⟩)
    have hp : P (Quot.mk (ProjRel F I) v) := projRel_refl F I v
    rw [h] at hp
    exact hp
  · exact Quot.sound

end ProjectiveSpace

section TwistedAction

def twistedActNZ {F : GaloisField} {I : Type} [FinIdx I] (L : SumLaws F I)
    (c : PGLCocycle F I) (g : F.G) (v : NZVec F I) : NZVec F I where
  val := matVec F (c.val g).mat (galActVec F g v.val)
  nonzero := by
    apply matVec_nonzero L (c.val g)
    rcases v.nonzero with ⟨i0, hi0⟩
    exact ⟨i0, act_ne_zero F g hi0⟩

lemma twistedActNZ_respects {F : GaloisField} {I : Type} [FinIdx I] (L : SumLaws F I)
    (c : PGLCocycle F I) (g : F.G) {v w : NZVec F I} (h : ProjRel F I v w) :
    ProjRel F I (twistedActNZ L c g v) (twistedActNZ L c g w) := by
  rcases h with ⟨lam, hlam, hvw⟩
  refine ⟨F.act g lam, act_ne_zero F g hlam, ?_⟩
  intro i
  have hwv : w.val = smulVec F lam v.val := funext hvw
  have h1 : (twistedActNZ L c g w).val =
      smulVec F (F.act g lam) (twistedActNZ L c g v).val := by
    simp only [twistedActNZ, hwv, galActVec_smulVec, matVec_smulVec L]
  exact congrFun h1 i

def twistedAct {F : GaloisField} {I : Type} [FinIdx I] (L : SumLaws F I)
    (c : PGLCocycle F I) (g : F.G) : ProjSpace F I → ProjSpace F I :=
  Quot.lift
    (fun v => Quot.mk (ProjRel F I) (twistedActNZ L c g v))
    (fun _ _ h => Quot.sound (twistedActNZ_respects L c g h))

lemma twistedAct_one {F : GaloisField} {I : Type} [FinIdx I] (L : SumLaws F I)
    (c : PGLCocycle F I) (x : ProjSpace F I) :
    twistedAct L c F.gOne x = x := by
  induction x using Quot.ind with
  | _ v =>
    apply Quot.sound
    rcases c.cocycle F.gOne F.gOne with ⟨lam, hlam, hcoc⟩
    rw [F.gOne_mul, galActMat_one] at hcoc
    let A := (c.val F.gOne).mat
    let B := (c.val F.gOne).inv
    have hId : matId F I = smulMat F lam A := by
      calc
        matId F I = matMul F B A := (c.val F.gOne).inv_mul.symm
        _ = matMul F B (smulMat F lam (matMul F A A)) := by rw [← hcoc]
        _ = smulMat F lam (matMul F B (matMul F A A)) := matMul_smulMat L lam B (matMul F A A)
        _ = smulMat F lam (matMul F (matMul F B A) A) := by rw [← matMul_assoc L]
        _ = smulMat F lam (matMul F (matId F I) A) := by rw [(c.val F.gOne).inv_mul]
        _ = smulMat F lam A := by rw [matMul_id_left L]
    refine ⟨lam, hlam, ?_⟩
    intro i
    have hv : v.val = smulVec F lam (twistedActNZ L c F.gOne v).val := by
      calc
        v.val = matVec F (matId F I) v.val := (matVec_id L v.val).symm
        _ = matVec F (smulMat F lam A) v.val := by rw [hId]
        _ = smulVec F lam (matVec F A v.val) := matVec_smulMat L lam A v.val
        _ = smulVec F lam (matVec F A (galActVec F F.gOne v.val)) := by rw [galActVec_one]
    exact congrFun hv i

lemma twistedAct_mul {F : GaloisField} {I : Type} [FinIdx I] (L : SumLaws F I)
    (c : PGLCocycle F I) (g h : F.G) (x : ProjSpace F I) :
    twistedAct L c (F.gMul g h) x = twistedAct L c g (twistedAct L c h x) := by
  induction x using Quot.ind with
  | _ v =>
    apply Quot.sound
    apply projRel_symm
    rcases c.cocycle g h with ⟨lam, hlam, hcoc⟩
    refine ⟨lam, hlam, ?_⟩
    intro i
    have hval : (twistedActNZ L c (F.gMul g h) v).val =
        smulVec F lam (twistedActNZ L c g (twistedActNZ L c h v)).val := by
      calc
        (twistedActNZ L c (F.gMul g h) v).val
            = matVec F (c.val (F.gMul g h)).mat (galActVec F (F.gMul g h) v.val) := rfl
        _ = matVec F (smulMat F lam (matMul F (c.val g).mat (galActMat F g (c.val h).mat)))
              (galActVec F g (galActVec F h v.val)) := by
            rw [hcoc, galActVec_mul]
        _ = smulVec F lam (matVec F (matMul F (c.val g).mat (galActMat F g (c.val h).mat))
              (galActVec F g (galActVec F h v.val))) := matVec_smulMat L _ _ _
        _ = smulVec F lam (matVec F (c.val g).mat
              (matVec F (galActMat F g (c.val h).mat) (galActVec F g (galActVec F h v.val)))) := by
            rw [matVec_assoc L]
        _ = smulVec F lam (matVec F (c.val g).mat
              (galActVec F g (matVec F (c.val h).mat (galActVec F h v.val)))) := by
            rw [matVec_galAct L]
    exact congrFun hval i

end TwistedAction

section KroneckerAndSegre

lemma kronMat_matMul (F : GaloisField) {m n : Nat}
    (A1 B1 : Mat F (Fin m)) (A2 B2 : Mat F (Fin n)) :
    matMul F (kronMat F A1 A2) (kronMat F B1 B2) =
    kronMat F (matMul F A1 B1) (matMul F A2 B2) := by
  funext p q
  rcases p with ⟨i, j⟩
  rcases q with ⟨i', j'⟩
  simp only [matMul, kronMat, FinIdx.sum, finSumProd]
  have h1 : (fun k1 : Fin m => finSum F (fun k2 : Fin n =>
      F.mul (F.mul (A1 i k1) (A2 j k2)) (F.mul (B1 k1 i') (B2 k2 j')))) =
      (fun k1 : Fin m => F.mul (F.mul (A1 i k1) (B1 k1 i'))
        (finSum F (fun k2 : Fin n => F.mul (A2 j k2) (B2 k2 j')))) := by
    funext k1
    rw [← finSum_mul_left]
    congr 1
    funext k2
    rw [F.mul_assoc, F.mul_assoc]
    congr 1
    rw [← F.mul_assoc, F.mul_comm (A2 j k2) (B1 k1 i'), F.mul_assoc]
  rw [h1, finSum_mul_right]

lemma kronMat_id (F : GaloisField) (m n : Nat) :
    kronMat F (matId F (Fin m)) (matId F (Fin n)) = matId F (Fin m × Fin n) := by
  funext p q
  rcases p with ⟨i, j⟩
  rcases q with ⟨i', j'⟩
  simp only [kronMat, matId]
  by_cases hi : i = i' <;> by_cases hj : j = j'
  · have hp : (i, j) = (i', j') := Prod.ext hi hj
    simp [hi, hj, hp, F.one_mul]
  · have hp : (i, j) ≠ (i', j') := fun heq => hj (congrArg Prod.snd heq)
    simp [hi, hj, hp, mul_zero]
  · have hp : (i, j) ≠ (i', j') := fun heq => hi (congrArg Prod.fst heq)
    simp [hi, hj, hp, zero_mul]
  · have hp : (i, j) ≠ (i', j') := fun heq => hi (congrArg Prod.fst heq)
    simp [hi, hj, hp, zero_mul]

lemma kronMat_smul_smul (F : GaloisField) {m n : Nat}
    (a b : F.El) (A : Mat F (Fin m)) (B : Mat F (Fin n)) :
    kronMat F (smulMat F a A) (smulMat F b B) =
    smulMat F (F.mul a b) (kronMat F A B) := by
  funext p q
  simp only [kronMat, smulMat]
  rw [F.mul_assoc, F.mul_assoc]
  congr 1
  rw [← F.mul_assoc, F.mul_comm (A p.1 q.1) b, F.mul_assoc]

lemma kronMat_galAct (F : GaloisField) {m n : Nat} (g : F.G)
    (A : Mat F (Fin m)) (B : Mat F (Fin n)) :
    kronMat F (galActMat F g A) (galActMat F g B) =
    galActMat F g (kronMat F A B) := by
  funext p q
  exact (F.act_mul_el g (A p.1 q.1) (B p.2 q.2)).symm

def kronGL (F : GaloisField) {m n : Nat}
    (A : GLMat F (Fin m)) (B : GLMat F (Fin n)) : GLMat F (Fin m × Fin n) where
  mat := kronMat F A.mat B.mat
  inv := kronMat F A.inv B.inv
  mul_inv := by rw [kronMat_matMul, A.mul_inv, B.mul_inv, kronMat_id]
  inv_mul := by rw [kronMat_matMul, A.inv_mul, B.inv_mul, kronMat_id]

def kronCocycle (F : GaloisField) {m n : Nat}
    (c1 : PGLCocycle F (Fin m)) (c2 : PGLCocycle F (Fin n)) : PGLCocycle F (Fin m × Fin n) where
  val g := kronGL F (c1.val g) (c2.val g)
  cocycle g h := by
    rcases c1.cocycle g h with ⟨l1, hl1, hc1⟩
    rcases c2.cocycle g h with ⟨l2, hl2, hc2⟩
    refine ⟨F.mul l1 l2, mul_ne_zero F hl1 hl2, ?_⟩
    show kronMat F (c1.val (F.gMul g h)).mat (c2.val (F.gMul g h)).mat = _
    rw [hc1, hc2, kronMat_smul_smul]
    simp only [kronGL]
    rw [← kronMat_galAct, kronMat_matMul]

lemma kronCocycle_cohomologous (F : GaloisField) {m n : Nat}
    {c1 c1' : PGLCocycle F (Fin m)} {c2 c2' : PGLCocycle F (Fin n)}
    (h1 : Cohomologous F c1 c1') (h2 : Cohomologous F c2 c2') :
    Cohomologous F (kronCocycle F c1 c2) (kronCocycle F c1' c2') := by
  rcases h1 with ⟨P1, hP1⟩
  rcases h2 with ⟨P2, hP2⟩
  refine ⟨kronGL F P1 P2, ?_⟩
  intro g
  rcases hP1 g with ⟨l1, hl1, hg1⟩
  rcases hP2 g with ⟨l2, hl2, hg2⟩
  refine ⟨F.mul l1 l2, mul_ne_zero F hl1 hl2, ?_⟩
  show kronMat F (c1'.val g).mat (c2'.val g).mat = _
  rw [hg1, hg2, kronMat_smul_smul]
  simp only [kronGL, kronCocycle]
  rw [← kronMat_galAct, kronMat_matMul, kronMat_matMul]

def kronVecNZ (F : GaloisField) {m n : Nat}
    (v : NZVec F (Fin m)) (w : NZVec F (Fin n)) : NZVec F (Fin m × Fin n) where
  val := kronVec F v.val w.val
  nonzero := by
    rcases v.nonzero with ⟨i0, hi0⟩
    rcases w.nonzero with ⟨j0, hj0⟩
    exact ⟨(i0, j0), mul_ne_zero F hi0 hj0⟩

lemma kronVecNZ_respects_left (F : GaloisField) {m n : Nat}
    {v1 v2 : NZVec F (Fin m)} (w : NZVec F (Fin n))
    (h : ProjRel F (Fin m) v1 v2) :
    ProjRel F (Fin m × Fin n) (kronVecNZ F v1 w) (kronVecNZ F v2 w) := by
  rcases h with ⟨c, hc, hv⟩
  refine ⟨c, hc, ?_⟩
  intro p
  simp only [kronVecNZ, kronVec]
  rw [hv p.1, F.mul_assoc]

lemma kronVecNZ_respects_right (F : GaloisField) {m n : Nat}
    (v : NZVec F (Fin m)) {w1 w2 : NZVec F (Fin n)}
    (h : ProjRel F (Fin n) w1 w2) :
    ProjRel F (Fin m × Fin n) (kronVecNZ F v w1) (kronVecNZ F v w2) := by
  rcases h with ⟨c, hc, hw⟩
  refine ⟨c, hc, ?_⟩
  intro p
  simp only [kronVecNZ, kronVec]
  rw [hw p.2, ← F.mul_assoc, F.mul_comm (v.val p.1) c, F.mul_assoc]

def segre (F : GaloisField) {m n : Nat} :
    ProjSpace F (Fin m) → ProjSpace F (Fin n) → ProjSpace F (Fin m × Fin n) :=
  Quot.lift
    (fun v => Quot.lift
      (fun w => Quot.mk (ProjRel F (Fin m × Fin n)) (kronVecNZ F v w))
      (fun _ _ hw => Quot.sound (kronVecNZ_respects_right F v hw)))
    (fun v1 v2 hv => by
      funext y
      induction y using Quot.ind with
      | _ w => exact Quot.sound (kronVecNZ_respects_left F w hv))

lemma matVec_kronMat_kronVec (F : GaloisField) {m n : Nat}
    (A : Mat F (Fin m)) (B : Mat F (Fin n)) (v : Fin m → F.El) (w : Fin n → F.El) :
    matVec F (kronMat F A B) (kronVec F v w) =
    kronVec F (matVec F A v) (matVec F B w) := by
  funext p
  rcases p with ⟨i, j⟩
  simp only [matVec, kronMat, kronVec, FinIdx.sum, finSumProd]
  have h1 : (fun k1 : Fin m => finSum F (fun k2 : Fin n =>
      F.mul (F.mul (A i k1) (B j k2)) (F.mul (v k1) (w k2)))) =
      (fun k1 : Fin m => F.mul (F.mul (A i k1) (v k1))
        (finSum F (fun k2 : Fin n => F.mul (B j k2) (w k2)))) := by
    funext k1
    rw [← finSum_mul_left]
    congr 1
    funext k2
    rw [F.mul_assoc, F.mul_assoc]
    congr 1
    rw [← F.mul_assoc, F.mul_comm (B j k2) (v k1), F.mul_assoc]
  rw [h1, finSum_mul_right]

lemma galActVec_kronVec (F : GaloisField) {m n : Nat} (g : F.G)
    (v : Fin m → F.El) (w : Fin n → F.El) :
    galActVec F g (kronVec F v w) = kronVec F (galActVec F g v) (galActVec F g w) := by
  funext p
  exact F.act_mul_el g (v p.1) (w p.2)

lemma segre_equivariant (F : GaloisField) (m n : Nat)
    (c1 : PGLCocycle F (Fin m)) (c2 : PGLCocycle F (Fin n))
    (g : F.G) (x : ProjSpace F (Fin m)) (y : ProjSpace F (Fin n)) :
    segre F (twistedAct (sumLawsFin F m) c1 g x) (twistedAct (sumLawsFin F n) c2 g y) =
    twistedAct (sumLawsProd F m n) (kronCocycle F c1 c2) g (segre F x y) := by
  induction x using Quot.ind with
  | _ v =>
    induction y using Quot.ind with
    | _ w =>
      apply Quot.sound
      have h : (kronVecNZ F (twistedActNZ (sumLawsFin F m) c1 g v)
          (twistedActNZ (sumLawsFin F n) c2 g w)).val =
          (twistedActNZ (sumLawsProd F m n) (kronCocycle F c1 c2) g (kronVecNZ F v w)).val := by
        simp only [kronVecNZ, twistedActNZ, kronCocycle, kronGL]
        rw [galActVec_kronVec, matVec_kronMat_kronVec]
      refine ⟨F.one, one_ne_zero F, fun p => ?_⟩
      rw [congrFun h p, F.one_mul]

lemma segre_injective (F : GaloisField) {m n : Nat}
    {x1 x2 : ProjSpace F (Fin m)} {y1 y2 : ProjSpace F (Fin n)}
    (h : segre F x1 y1 = segre F x2 y2) : x1 = x2 ∧ y1 = y2 := by
  induction x1 using Quot.ind with
  | _ v1 =>
    induction y1 using Quot.ind with
    | _ w1 =>
      induction x2 using Quot.ind with
      | _ v2 =>
        induction y2 using Quot.ind with
        | _ w2 =>
          have hrel := (projSpace_eq_iff F (Fin m × Fin n)).mp h
          rcases hrel with ⟨c, hc, hvw⟩
          rcases v1.nonzero with ⟨i0, hi0⟩
          rcases w1.nonzero with ⟨j0, hj0⟩
          have h0 : F.mul (v2.val i0) (w2.val j0) = F.mul c (F.mul (v1.val i0) (w1.val j0)) :=
            hvw (i0, j0)
          have hne : F.mul (v2.val i0) (w2.val j0) ≠ F.zero := by
            rw [h0]
            exact mul_ne_zero F hc (mul_ne_zero F hi0 hj0)
          have hv2 : v2.val i0 ≠ F.zero := by
            intro hz; apply hne; rw [hz, zero_mul]
          have hw2 : w2.val j0 ≠ F.zero := by
            intro hz; apply hne; rw [hz, mul_zero]
          constructor
          · apply Quot.sound
            refine ⟨F.mul (F.mul c (w1.val j0)) (F.inv (w2.val j0)),
              mul_ne_zero F (mul_ne_zero F hc hj0) (inv_ne_zero F hw2), ?_⟩
            intro i
            have hi := hvw (i, j0)
            simp only [kronVecNZ, kronVec] at hi
            calc
              v2.val i = F.mul (F.mul (v2.val i) (w2.val j0)) (F.inv (w2.val j0)) := by
                rw [F.mul_assoc, F.mul_inv_cancel hw2, mul_one]
              _ = F.mul (F.mul c (F.mul (v1.val i) (w1.val j0))) (F.inv (w2.val j0)) := by
                rw [hi]
              _ = F.mul (F.mul (F.mul c (w1.val j0)) (F.inv (w2.val j0))) (v1.val i) := by
                rw [F.mul_comm (v1.val i) (w1.val j0),
                    ← F.mul_assoc c (w1.val j0) (v1.val i),
                    F.mul_assoc (F.mul c (w1.val j0)) (v1.val i) (F.inv (w2.val j0)),
                    F.mul_comm (v1.val i) (F.inv (w2.val j0)),
                    ← F.mul_assoc (F.mul c (w1.val j0)) (F.inv (w2.val j0)) (v1.val i)]
          · apply Quot.sound
            refine ⟨F.mul (F.mul c (v1.val i0)) (F.inv (v2.val i0)),
              mul_ne_zero F (mul_ne_zero F hc hi0) (inv_ne_zero F hv2), ?_⟩
            intro j
            have hj := hvw (i0, j)
            simp only [kronVecNZ, kronVec] at hj
            calc
              w2.val j = F.mul (F.inv (v2.val i0)) (F.mul (v2.val i0) (w2.val j)) := by
                rw [← F.mul_assoc, inv_mul_cancel F hv2, F.one_mul]
              _ = F.mul (F.inv (v2.val i0)) (F.mul c (F.mul (v1.val i0) (w1.val j))) := by
                rw [hj]
              _ = F.mul (F.mul (F.mul c (v1.val i0)) (F.inv (v2.val i0))) (w1.val j) := by
                rw [← F.mul_assoc c (v1.val i0) (w1.val j),
                    ← F.mul_assoc (F.inv (v2.val i0)) (F.mul c (v1.val i0)) (w1.val j),
                    F.mul_comm (F.inv (v2.val i0)) (F.mul c (v1.val i0))]

lemma segre_iff_locus (F : GaloisField) {m n : Nat} (p : ProjSpace F (Fin m × Fin n)) :
    (∃ x y, segre F x y = p) ↔ IsSegreLocus F p := by
  constructor
  · rintro ⟨x, y, rfl⟩
    induction x using Quot.ind with
    | _ v =>
      induction y using Quot.ind with
      | _ w =>
        refine ⟨kronVecNZ F v w, rfl, ?_⟩
        intro i1 i2 j1 j2
        simp only [kronVecNZ, kronVec]
        rw [F.mul_assoc, F.mul_assoc]
        congr 1
        rw [← F.mul_assoc (w.val j1), F.mul_comm (w.val j1) (v.val i2), F.mul_assoc (v.val i2),
            F.mul_comm (w.val j1) (w.val j2), ← F.mul_assoc (v.val i2),
            F.mul_comm (v.val i2) (w.val j2), F.mul_assoc (w.val j2)]
  · rintro ⟨z, hz, hmin⟩
    rcases z.nonzero with ⟨⟨i0, j0⟩, h0⟩
    let v : NZVec F (Fin m) :=
      { val := fun i => z.val (i, j0)
        nonzero := ⟨i0, h0⟩ }
    let w : NZVec F (Fin n) :=
      { val := fun j => F.mul (z.val (i0, j)) (F.inv (z.val (i0, j0)))
        nonzero := ⟨j0, by rw [F.mul_inv_cancel h0]; exact one_ne_zero F⟩ }
    refine ⟨Quot.mk (ProjRel F (Fin m)) v, Quot.mk (ProjRel F (Fin n)) w, ?_⟩
    rw [← hz]
    apply Quot.sound
    have heq : ∀ p : Fin m × Fin n, z.val p = (kronVecNZ F v w).val p := by
      intro ⟨i, j⟩
      simp only [kronVecNZ, kronVec, v, w]
      rw [← F.mul_assoc, hmin i i0 j0 j, F.mul_assoc, F.mul_inv_cancel h0, mul_one]
    refine ⟨F.one, one_ne_zero F, ?_⟩
    intro p
    rw [← heq p, F.one_mul]

lemma segre_linear_span (F : GaloisField) {m n : Nat} (L : Fin m × Fin n → F.El)
    (hL : ∀ (v : Fin m → F.El) (w : Fin n → F.El),
      finSumProd F (fun p => F.mul (L p) (kronVec F v w p)) = F.zero) :
    ∀ p : Fin m × Fin n, L p = F.zero := by
  intro ⟨i0, j0⟩
  let v : Fin m → F.El := fun i => if i = i0 then F.one else F.zero
  let w : Fin n → F.El := fun j => if j = j0 then F.one else F.zero
  have h := hL v w
  have hfun : (fun p : Fin m × Fin n => F.mul (L p) (kronVec F v w p)) =
      (fun p : Fin m × Fin n => if p = (i0, j0) then L p else F.zero) := by
    funext ⟨i, j⟩
    simp only [kronVec, v, w]
    by_cases hi : i = i0 <;> by_cases hj : j = j0
    · have hp : (i, j) = (i0, j0) := Prod.ext hi hj
      simp [hi, hj, hp, F.one_mul, mul_one]
    · have hp : (i, j) ≠ (i0, j0) := fun heq => hj (congrArg Prod.snd heq)
      simp [hi, hj, hp, mul_zero]
    · have hp : (i, j) ≠ (i0, j0) := fun heq => hi (congrArg Prod.fst heq)
      simp [hi, hj, hp, zero_mul, mul_zero]
    · have hp : (i, j) ≠ (i0, j0) := fun heq => hi (congrArg Prod.fst heq)
      simp [hi, hj, hp, zero_mul, mul_zero]
  rw [hfun, finSumProd_ite_eq] at h
  exact h

end KroneckerAndSegre

section CocycleUniqueness

def basis1 (F : GaloisField) {m : Nat} (i0 : Fin m) : Fin m → F.El :=
  fun i => if i = i0 then F.one else F.zero

def basis2 (F : GaloisField) {n : Nat} (j0 : Fin n) : Fin n → F.El :=
  fun j => if j = j0 then F.one else F.zero

lemma act_basis1 (F : GaloisField) {m : Nat} (g : F.G) (i0 i : Fin m) :
    F.act g (basis1 F i0 i) = basis1 F i0 i := by
  simp only [basis1]
  split
  · exact F.act_one_el g
  · exact F.act_zero g

lemma act_basis2 (F : GaloisField) {n : Nat} (g : F.G) (j0 j : Fin n) :
    F.act g (basis2 F j0 j) = basis2 F j0 j := by
  simp only [basis2]
  split
  · exact F.act_one_el g
  · exact F.act_zero g

lemma kronVec_basis (F : GaloisField) {m n : Nat} (i0 : Fin m) (j0 : Fin n) :
    kronVec F (basis1 F i0) (basis2 F j0) =
    (fun p : Fin m × Fin n => if p = (i0, j0) then F.one else F.zero) := by
  funext ⟨i, j⟩
  simp only [kronVec, basis1, basis2]
  by_cases hi : i = i0 <;> by_cases hj : j = j0
  · have hp : (i, j) = (i0, j0) := Prod.ext hi hj
    simp [hi, hj, hp, F.one_mul]
  · have hp : (i, j) ≠ (i0, j0) := fun heq => hj (congrArg Prod.snd heq)
    simp [hi, hj, hp, mul_zero]
  · have hp : (i, j) ≠ (i0, j0) := fun heq => hi (congrArg Prod.fst heq)
    simp [hi, hj, hp, zero_mul]
  · have hp : (i, j) ≠ (i0, j0) := fun heq => hi (congrArg Prod.fst heq)
    simp [hi, hj, hp, zero_mul]

lemma matVec_kron_basis (F : GaloisField) {m n : Nat}
    (T : Mat F (Fin m × Fin n)) (i0 : Fin m) (j0 : Fin n) (p : Fin m × Fin n) :
    matVec F T (kronVec F (basis1 F i0) (basis2 F j0)) p = T p (i0, j0) := by
  rw [kronVec_basis]
  simp only [matVec, FinIdx.sum]
  have h : (fun q : Fin m × Fin n =>
      F.mul (T p q) (if q = (i0, j0) then F.one else F.zero)) =
      (fun q : Fin m × Fin n => if q = (i0, j0) then T p q else F.zero) := by
    funext q
    by_cases hq : q = (i0, j0)
    · simp [hq, mul_one]
    · simp [hq, mul_zero]
  rw [h, finSumProd_ite_eq]

lemma cocycle_uniqueness (F : GaloisField) {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (c1 : PGLCocycle F (Fin m)) (c2 : PGLCocycle F (Fin n))
    (c : PGLCocycle F (Fin m × Fin n))
    (heq : ∀ g x y,
      segre F (twistedAct (sumLawsFin F m) c1 g x) (twistedAct (sumLawsFin F n) c2 g y) =
      twistedAct (sumLawsProd F m n) c g (segre F x y)) :
    ∀ g, PGLRel F (c.val g) ((kronCocycle F c1 c2).val g) := by
  intro g
  let L := sumLawsProd F m n
  let M := (kronCocycle F c1 c2).val g
  let N := c.val g
  let T := matMul F N.inv M.mat
  have hfix : ∀ (v : NZVec F (Fin m)) (w : NZVec F (Fin n)),
      (∀ i, F.act g (v.val i) = v.val i) →
      (∀ j, F.act g (w.val j) = w.val j) →
      ∃ lam : F.El, lam ≠ F.zero ∧
        matVec F T (kronVec F v.val w.val) = smulVec F lam (kronVec F v.val w.val) := by
    intro v w hv hw
    have h1 := heq g (Quot.mk (ProjRel F (Fin m)) v) (Quot.mk (ProjRel F (Fin n)) w)
    have hseg := segre_equivariant F m n c1 c2 g
      (Quot.mk (ProjRel F (Fin m)) v) (Quot.mk (ProjRel F (Fin n)) w)
    have h2 : twistedAct L c g (segre F (Quot.mk (ProjRel F (Fin m)) v) (Quot.mk (ProjRel F (Fin n)) w)) =
        twistedAct L (kronCocycle F c1 c2) g (segre F (Quot.mk (ProjRel F (Fin m)) v) (Quot.mk (ProjRel F (Fin n)) w)) :=
      h1.symm.trans hseg
    have hrel := (projSpace_eq_iff F (Fin m × Fin n)).mp h2
    rcases hrel with ⟨lam, hlam, hpt⟩
    refine ⟨lam, hlam, ?_⟩
    have hgvw : galActVec F g (kronVec F v.val w.val) = kronVec F v.val w.val := by
      funext ⟨i, j⟩
      simp only [galActVec, kronVec]
      rw [F.act_mul_el, hv i, hw j]
    have hmat : matVec F M.mat (kronVec F v.val w.val) =
        smulVec F lam (matVec F N.mat (kronVec F v.val w.val)) := by
      funext p
      have hp := hpt p
      simp only [twistedActNZ, kronVecNZ] at hp
      rw [hgvw] at hp
      exact hp
    calc
      matVec F T (kronVec F v.val w.val)
          = matVec F N.inv (matVec F M.mat (kronVec F v.val w.val)) := matVec_assoc L N.inv M.mat _
      _ = matVec F N.inv (smulVec F lam (matVec F N.mat (kronVec F v.val w.val))) := by rw [hmat]
      _ = smulVec F lam (matVec F N.inv (matVec F N.mat (kronVec F v.val w.val))) := matVec_smulVec L _ _ _
      _ = smulVec F lam (matVec F (matMul F N.inv N.mat) (kronVec F v.val w.val)) := by rw [← matVec_assoc L]
      _ = smulVec F lam (matVec F (matId F (Fin m × Fin n)) (kronVec F v.val w.val)) := by rw [N.inv_mul]
      _ = smulVec F lam (kronVec F v.val w.val) := by rw [matVec_id L]
  have hdiag : ∀ p q : Fin m × Fin n, p ≠ q → T p q = F.zero := by
    intro p ⟨i0, j0⟩ hpq
    let v : NZVec F (Fin m) :=
      { val := basis1 F i0
        nonzero := ⟨i0, by simp [basis1, one_ne_zero F]⟩ }
    let w : NZVec F (Fin n) :=
      { val := basis2 F j0
        nonzero := ⟨j0, by simp [basis2, one_ne_zero F]⟩ }
    rcases hfix v w (fun i => act_basis1 F g i0 i)
        (fun j => act_basis2 F g j0 j) with ⟨lam, _, hT⟩
    have hp := congrFun hT p
    rw [matVec_kron_basis] at hp
    rw [hp]
    simp only [smulVec, v, w]
    rw [kronVec_basis]
    simp [hpq, mul_zero]
  have hdiag_nz : ∀ p : Fin m × Fin n, T p p ≠ F.zero := by
    intro ⟨i0, j0⟩
    let v : NZVec F (Fin m) :=
      { val := basis1 F i0
        nonzero := ⟨i0, by simp [basis1, one_ne_zero F]⟩ }
    let w : NZVec F (Fin n) :=
      { val := basis2 F j0
        nonzero := ⟨j0, by simp [basis2, one_ne_zero F]⟩ }
    rcases hfix v w (fun i => act_basis1 F g i0 i)
        (fun j => act_basis2 F g j0 j) with ⟨lam, hlam, hT⟩
    have hp := congrFun hT (i0, j0)
    rw [matVec_kron_basis] at hp
    rw [hp]
    simp only [smulVec, v, w]
    rw [kronVec_basis]
    simp [mul_one, hlam]
  have heq_row : ∀ i0 i1 : Fin m, ∀ j0 : Fin n, T (i0, j0) (i0, j0) = T (i1, j0) (i1, j0) := by
    intro i0 i1 j0
    by_cases hi : i0 = i1
    · subst hi; rfl
    · let v : NZVec F (Fin m) :=
        { val := fun i => F.add (basis1 F i0 i) (basis1 F i1 i)
          nonzero := ⟨i0, by
            have hne : i0 ≠ i1 := hi
            simp [basis1, hne, add_zero, one_ne_zero F]⟩ }
      let w : NZVec F (Fin n) :=
        { val := basis2 F j0
          nonzero := ⟨j0, by simp [basis2, one_ne_zero F]⟩ }
      have hv : ∀ i, F.act g (v.val i) = v.val i := by
        intro i
        simp only [v]
        rw [F.act_add, act_basis1 F g i0 i, act_basis1 F g i1 i]
      rcases hfix v w hv (fun j => act_basis2 F g j0 j) with ⟨lam, _, hT⟩
      have hk : kronVec F v.val w.val =
          (fun p => F.add (kronVec F (basis1 F i0) (basis2 F j0) p)
                          (kronVec F (basis1 F i1) (basis2 F j0) p)) := by
        funext ⟨i, j⟩
        simp only [kronVec, v, w]
        rw [right_distrib]
      have hlhs : ∀ p, matVec F T (kronVec F v.val w.val) p = F.add (T p (i0, j0)) (T p (i1, j0)) := by
        intro p
        rw [hk, matVec_add L]
        dsimp only
        rw [matVec_kron_basis, matVec_kron_basis]
      have hp0 := congrFun hT (i0, j0)
      rw [hlhs] at hp0
      have hne01 : (i0, j0) ≠ (i1, j0) := fun heq => hi (congrArg Prod.fst heq)
      rw [hdiag (i0, j0) (i1, j0) hne01, add_zero] at hp0
      simp only [smulVec, hk, kronVec_basis] at hp0
      simp [hne01, add_zero, mul_one] at hp0
      have hp1 := congrFun hT (i1, j0)
      rw [hlhs] at hp1
      have hne10 : (i1, j0) ≠ (i0, j0) := fun heq => hi (congrArg Prod.fst heq).symm
      rw [hdiag (i1, j0) (i0, j0) hne10, F.zero_add] at hp1
      simp only [smulVec, hk, kronVec_basis] at hp1
      simp [hne10, F.zero_add, mul_one] at hp1
      rw [hp0, hp1]
  have heq_col : ∀ i0 : Fin m, ∀ j0 j1 : Fin n, T (i0, j0) (i0, j0) = T (i0, j1) (i0, j1) := by
    intro i0 j0 j1
    by_cases hj : j0 = j1
    · subst hj; rfl
    · let v : NZVec F (Fin m) :=
        { val := basis1 F i0
          nonzero := ⟨i0, by simp [basis1, one_ne_zero F]⟩ }
      let w : NZVec F (Fin n) :=
        { val := fun j => F.add (basis2 F j0 j) (basis2 F j1 j)
          nonzero := ⟨j0, by
            have hne : j0 ≠ j1 := hj
            simp [basis2, hne, add_zero, one_ne_zero F]⟩ }
      have hw : ∀ j, F.act g (w.val j) = w.val j := by
        intro j
        simp only [w]
        rw [F.act_add, act_basis2 F g j0 j, act_basis2 F g j1 j]
      rcases hfix v w (fun i => act_basis1 F g i0 i) hw with ⟨lam, _, hT⟩
      have hk : kronVec F v.val w.val =
          (fun p => F.add (kronVec F (basis1 F i0) (basis2 F j0) p)
                          (kronVec F (basis1 F i0) (basis2 F j1) p)) := by
        funext ⟨i, j⟩
        simp only [kronVec, v, w]
        rw [F.left_distrib]
      have hlhs : ∀ p, matVec F T (kronVec F v.val w.val) p = F.add (T p (i0, j0)) (T p (i0, j1)) := by
        intro p
        rw [hk, matVec_add L]
        dsimp only
        rw [matVec_kron_basis, matVec_kron_basis]
      have hp0 := congrFun hT (i0, j0)
      rw [hlhs] at hp0
      have hne01 : (i0, j0) ≠ (i0, j1) := fun heq => hj (congrArg Prod.snd heq)
      rw [hdiag (i0, j0) (i0, j1) hne01, add_zero] at hp0
      simp only [smulVec, hk, kronVec_basis] at hp0
      simp [hne01, add_zero, mul_one] at hp0
      have hp1 := congrFun hT (i0, j1)
      rw [hlhs] at hp1
      have hne10 : (i0, j1) ≠ (i0, j0) := fun heq => hj (congrArg Prod.snd heq).symm
      rw [hdiag (i0, j1) (i0, j0) hne10, F.zero_add] at hp1
      simp only [smulVec, hk, kronVec_basis] at hp1
      simp [hne10, F.zero_add, mul_one] at hp1
      rw [hp0, hp1]
  let p0 : Fin m × Fin n := (⟨0, hm⟩, ⟨0, hn⟩)
  let lam0 := T p0 p0
  refine ⟨lam0, hdiag_nz p0, ?_⟩
  have hT_eq : T = smulMat F lam0 (matId F (Fin m × Fin n)) := by
    funext p q
    simp only [smulMat, matId]
    by_cases hpq : p = q
    · subst hpq
      simp only [ite_true, mul_one]
      rcases p with ⟨i, j⟩
      calc
        T (i, j) (i, j) = T (p0.1, j) (p0.1, j) := heq_row i p0.1 j
        _ = T p0 p0 := heq_col p0.1 j p0.2
    · simp only [hpq, ite_false, mul_zero]
      exact hdiag p q hpq
  calc
    M.mat = matMul F (matId F (Fin m × Fin n)) M.mat := (matMul_id_left L M.mat).symm
    _ = matMul F (matMul F N.mat N.inv) M.mat := by rw [N.mul_inv]
    _ = matMul F N.mat (matMul F N.inv M.mat) := matMul_assoc L N.mat N.inv M.mat
    _ = matMul F N.mat (smulMat F lam0 (matId F (Fin m × Fin n))) := by
        change matMul F N.mat T = _
        rw [hT_eq]
    _ = smulMat F lam0 (matMul F N.mat (matId F (Fin m × Fin n))) := matMul_smulMat L lam0 N.mat _
    _ = smulMat F lam0 N.mat := by rw [matMul_id_right L]

end CocycleUniqueness

end OMA.P_mo_126889

theorem OMA.solution : type_of% @OMA.S_mo_126889.main := by
  intro F m n hm hn
  refine ⟨OMA.P_mo_126889.kronCocycle F,
    OMA.P_mo_126889.twistedAct (OMA.P_mo_126889.sumLawsFin F m),
    OMA.P_mo_126889.twistedAct (OMA.P_mo_126889.sumLawsFin F n),
    OMA.P_mo_126889.twistedAct (OMA.P_mo_126889.sumLawsProd F m n),
    OMA.P_mo_126889.segre F, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c1 c1' c2 c2' h1 h2
    exact OMA.P_mo_126889.kronCocycle_cohomologous F h1 h2
  · intro c g h x
    exact ⟨OMA.P_mo_126889.twistedAct_one (OMA.P_mo_126889.sumLawsFin F m) c x,
           OMA.P_mo_126889.twistedAct_mul (OMA.P_mo_126889.sumLawsFin F m) c g h x⟩
  · intro c g h y
    exact ⟨OMA.P_mo_126889.twistedAct_one (OMA.P_mo_126889.sumLawsFin F n) c y,
           OMA.P_mo_126889.twistedAct_mul (OMA.P_mo_126889.sumLawsFin F n) c g h y⟩
  · intro c g h p
    exact ⟨OMA.P_mo_126889.twistedAct_one (OMA.P_mo_126889.sumLawsProd F m n) c p,
           OMA.P_mo_126889.twistedAct_mul (OMA.P_mo_126889.sumLawsProd F m n) c g h p⟩
  · intro c1 c2 g x y
    exact OMA.P_mo_126889.segre_equivariant F m n c1 c2 g x y
  · intro x1 y1 x2 y2 h
    exact OMA.P_mo_126889.segre_injective F h
  · intro p
    exact OMA.P_mo_126889.segre_iff_locus F p
  · intro L hL p
    exact OMA.P_mo_126889.segre_linear_span F L hL p
  · intro c1 c2 c heq
    exact OMA.P_mo_126889.cocycle_uniqueness F hm hn c1 c2 c heq
  · intro v w X Y hX hY
    rcases hX with ⟨u1, hu1⟩
    rcases hY with ⟨u2, hu2⟩
    refine ⟨fun p => F.mul (u1 p.1) (u2 p.2), ?_⟩
    intro p q
    simp only [kronMat, kronVec]
    rw [hu1 p.1 q.1, hu2 p.2 q.2, F.mul_assoc, F.mul_assoc]
    congr 1
    rw [← F.mul_assoc (v.val q.1), F.mul_comm (v.val q.1) (u2 p.2), F.mul_assoc (u2 p.2)]
