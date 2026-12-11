import OMAStatements.S_mo_481032

-- Proof by kent234535 (closed PR #249008, rejected only for filing order); recovered and resubmitted.

namespace OMA.S_mo_481032.Proof

open OMA.S_mo_481032

/-! ## Section 1: Elementary Field, Group, F-Algebra, and finSum lemmas -/

private theorem field_add_zero (K : FieldData) (a : K.Carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem field_add_right_neg (K : FieldData) (a : K.Carrier) : K.add a (K.neg a) = K.zero := by
  rw [K.add_comm, K.add_left_neg]

private theorem field_add_left_cancel (K : FieldData) {a b c : K.Carrier}
    (h : K.add a b = K.add a c) : b = c := by
  have h1 := congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, K.add_left_neg, K.zero_add, K.zero_add] at h1
  exact h1

private theorem field_mul_one (K : FieldData) (a : K.Carrier) : K.mul a K.one = a := by
  rw [K.mul_comm, K.one_mul]

private theorem field_right_distrib (K : FieldData) (a b c : K.Carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

private theorem field_mul_zero (K : FieldData) (a : K.Carrier) : K.mul a K.zero = K.zero := by
  have h : K.add (K.mul a K.zero) (K.mul a K.zero) = K.add (K.mul a K.zero) K.zero := by
    rw [← K.left_distrib, K.zero_add, field_add_zero]
  exact field_add_left_cancel K h

private theorem field_zero_mul (K : FieldData) (a : K.Carrier) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, field_mul_zero]

private theorem field_eq_zero_of_mul_eq_zero (K : FieldData) {a b : K.Carrier}
    (h : K.mul a b = K.zero) (ha : a ≠ K.zero) : b = K.zero := by
  have h1 := congrArg (K.mul (K.inv a)) h
  rw [← K.mul_assoc, K.mul_comm (K.inv a) a, K.mul_inv_cancel a ha, K.one_mul, field_mul_zero] at h1
  exact h1

private theorem field_idem_zero_or_one (K : FieldData) (e : K.Carrier)
    (he : K.mul e e = e) : e = K.zero ∨ e = K.one := by
  by_cases h0 : e = K.zero
  · exact Or.inl h0
  · right
    have h1 := congrArg (K.mul (K.inv e)) he
    rw [← K.mul_assoc, K.mul_comm (K.inv e) e, K.mul_inv_cancel e h0, K.one_mul] at h1
    exact h1

private theorem falg_add_zero {F : FieldData} (A : FAlg F) (a : A.Carrier) :
    A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem falg_add_left_cancel {F : FieldData} (A : FAlg F) {a b c : A.Carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

private theorem falg_zero_smul {F : FieldData} (A : FAlg F) (a : A.Carrier) :
    A.smul F.zero a = A.zero := by
  have h : A.add (A.smul F.zero a) (A.smul F.zero a) = A.add (A.smul F.zero a) A.zero := by
    rw [← A.add_smul, F.zero_add, falg_add_zero]
  exact falg_add_left_cancel A h

private theorem falgHom_map_zero {F : FieldData} {A B : FAlg F} (φ : FAlgHom A B) :
    φ.toFun A.zero = B.zero := by
  have h : B.add (φ.toFun A.zero) (φ.toFun A.zero) = B.add (φ.toFun A.zero) B.zero := by
    rw [← φ.map_add, A.zero_add, falg_add_zero]
  exact falg_add_left_cancel B h

private theorem falgHom_ext {F : FieldData} {A B : FAlg F} {φ ψ : FAlgHom A B}
    (h : ∀ a, φ.toFun a = ψ.toFun a) : φ = ψ := by
  cases φ; cases ψ; congr 1; funext a; exact h a

private theorem gsetHom_ext {G : FinGroup} {S T : GSet G} {f g : GSetHom S T}
    (h : ∀ s, f.toFun s = g.toFun s) : f = g := by
  cases f; cases g; congr 1; funext s; exact h s

private theorem group_left_cancel (G : FinGroup) {a b c : G.Carrier}
    (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  have hl : G.mul (G.inv a) (G.mul a b) = b := by
    rw [← G.mul_assoc, G.mul_left_inv, G.one_mul]
  have hr : G.mul (G.inv a) (G.mul a c) = c := by
    rw [← G.mul_assoc, G.mul_left_inv, G.one_mul]
  rw [hl, hr] at h1
  exact h1

private theorem group_mul_one (G : FinGroup) (a : G.Carrier) : G.mul a G.one = a := by
  apply group_left_cancel G (a := G.inv a)
  rw [← G.mul_assoc, G.mul_left_inv, G.one_mul]

private theorem group_mul_right_inv (G : FinGroup) (a : G.Carrier) : G.mul a (G.inv a) = G.one := by
  apply group_left_cancel G (a := G.inv a)
  rw [← G.mul_assoc, G.mul_left_inv, G.one_mul, group_mul_one]

private theorem group_inv_inv (G : FinGroup) (a : G.Carrier) : G.inv (G.inv a) = a := by
  have h1 := congrArg (G.mul (G.inv (G.inv a))) (G.mul_left_inv a)
  rw [← G.mul_assoc, G.mul_left_inv, G.one_mul, group_mul_one] at h1
  exact h1.symm

private theorem group_inv_mul (G : FinGroup) (a b : G.Carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  have h1 : G.mul (G.mul (G.inv b) (G.inv a)) (G.mul a b) = G.one := by
    rw [G.mul_assoc, ← G.mul_assoc (G.inv a) a b, G.mul_left_inv, G.one_mul, G.mul_left_inv]
  have h2 := congrArg (fun z => G.mul z (G.inv (G.mul a b))) h1
  rw [G.mul_assoc, group_mul_right_inv, group_mul_one, G.one_mul] at h2
  exact h2.symm

private theorem incl_inj (B : GaloisBase) {c1 c2 : B.F.Carrier}
    (h : B.incl c1 = B.incl c2) : c1 = c2 := by
  by_contra hne
  let d := B.F.add c1 (B.F.neg c2)
  have hd : d ≠ B.F.zero := by
    intro h0
    apply hne
    have h1 := congrArg (fun z => B.F.add z c2) h0
    rw [B.F.add_assoc, B.F.add_left_neg, field_add_zero, B.F.zero_add] at h1
    exact h1
  have hincl_neg : B.incl (B.F.neg c2) = B.Ω.neg (B.incl c2) := by
    have h0 : B.Ω.add (B.incl (B.F.neg c2)) (B.incl c2) = B.Ω.add (B.Ω.neg (B.incl c2)) (B.incl c2) := by
      rw [← B.incl_add, B.F.add_left_neg, B.incl_zero, B.Ω.add_left_neg]
    rw [B.Ω.add_comm _ (B.incl c2), B.Ω.add_comm _ (B.incl c2)] at h0
    exact field_add_left_cancel B.Ω h0
  have hd0 : B.incl d = B.Ω.zero := by
    change B.incl (B.F.add c1 (B.F.neg c2)) = B.Ω.zero
    rw [B.incl_add, hincl_neg, h, field_add_right_neg]
  have h1 : B.Ω.one = B.Ω.zero := by
    rw [← B.incl_one, ← B.F.mul_inv_cancel d hd, B.incl_mul, hd0, field_zero_mul]
  exact B.Ω.zero_ne_one h1.symm

/-! ### `finSum` algebra -/

private theorem finSum_congr {α : Type} {z : α} {add : α → α → α} {m : Nat}
    {f g : Fin m → α} (h : ∀ i, f i = g i) :
    finSum z add f = finSum z add g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

private theorem finSum_zero_field (K : FieldData) (m : Nat) :
    finSum K.zero K.add (fun _ : Fin m => K.zero) = K.zero := by
  induction m with
  | zero => rfl
  | succ k ih => simp only [finSum, ih, K.zero_add]

private theorem finSum_add_field (K : FieldData) {m : Nat} (f g : Fin m → K.Carrier) :
    finSum K.zero K.add (fun i => K.add (f i) (g i)) =
      K.add (finSum K.zero K.add f) (finSum K.zero K.add g) := by
  induction m with
  | zero => exact (K.zero_add K.zero).symm
  | succ k ih =>
    simp only [finSum, ih]
    rw [K.add_assoc, K.add_assoc]
    congr 1
    rw [← K.add_assoc, K.add_comm (finSum K.zero K.add (fun i : Fin k => g i.castSucc)) (f (Fin.last k)),
        K.add_assoc]

private theorem finSum_mul_left_field (K : FieldData) {m : Nat} (c : K.Carrier) (f : Fin m → K.Carrier) :
    K.mul c (finSum K.zero K.add f) = finSum K.zero K.add (fun i => K.mul c (f i)) := by
  induction m with
  | zero => exact field_mul_zero K c
  | succ k ih =>
    simp only [finSum, K.left_distrib, ih]

private theorem finSum_mul_right_field (K : FieldData) {m : Nat} (f : Fin m → K.Carrier) (c : K.Carrier) :
    K.mul (finSum K.zero K.add f) c = finSum K.zero K.add (fun i => K.mul (f i) c) := by
  rw [K.mul_comm, finSum_mul_left_field]
  exact finSum_congr (fun i => K.mul_comm c (f i))

private theorem finSum_swap_field (K : FieldData) {m n : Nat} (f : Fin m → Fin n → K.Carrier) :
    finSum K.zero K.add (fun i => finSum K.zero K.add (fun j => f i j)) =
      finSum K.zero K.add (fun j => finSum K.zero K.add (fun i => f i j)) := by
  induction m with
  | zero => exact (finSum_zero_field K n).symm
  | succ k ih =>
    simp only [finSum, ih, finSum_add_field]

private theorem fin_castSucc_ne_last {k : Nat} (i : Fin k) : i.castSucc ≠ Fin.last k :=
  fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h)

private theorem fin_castSucc_inj {k : Nat} {i j : Fin k} (h : i.castSucc = j.castSucc) : i = j :=
  Fin.ext (congrArg (Fin.val : Fin (k + 1) → Nat) h)

private theorem finSum_ite_eq_field (K : FieldData) {m : Nat} (i0 : Fin m) (f : Fin m → K.Carrier) :
    finSum K.zero K.add (fun i => if i = i0 then f i else K.zero) = f i0 := by
  induction m with
  | zero => exact i0.elim0
  | succ k ih =>
    simp only [finSum]
    refine Fin.lastCases ?_ ?_ i0
    · have h0 : finSum K.zero K.add (fun i : Fin k => if i.castSucc = Fin.last k then f i.castSucc else K.zero) = K.zero := by
        rw [finSum_congr (fun i => if_neg (fin_castSucc_ne_last i))]
        exact finSum_zero_field K k
      rw [h0, K.zero_add, if_pos rfl]
    · intro j
      have h1 : finSum K.zero K.add (fun i : Fin k => if i.castSucc = j.castSucc then f i.castSucc else K.zero) =
          finSum K.zero K.add (fun i : Fin k => if i = j then f i.castSucc else K.zero) :=
        finSum_congr (fun i => by
          by_cases h : i = j
          · subst h; simp only [↓reduceIte]
          · have hne : i.castSucc ≠ j.castSucc := fun heq => h (fin_castSucc_inj heq)
            simp only [h, hne, ↓reduceIte])
      rw [h1, ih j (fun i => f i.castSucc), if_neg (fin_castSucc_ne_last j).symm, field_add_zero]

private theorem finSum_ite_eq'_field (K : FieldData) {m : Nat} (i0 : Fin m) (f : Fin m → K.Carrier) :
    finSum K.zero K.add (fun i => if i0 = i then f i else K.zero) = f i0 := by
  have h0 : finSum K.zero K.add (fun i => if i0 = i then f i else K.zero) =
      finSum K.zero K.add (fun i => if i = i0 then f i else K.zero) :=
    finSum_congr (fun i => by
      by_cases h : i = i0
      · subst h; simp only [↓reduceIte]
      · have h' : i0 ≠ i := fun heq => h heq.symm
        simp only [h, h', ↓reduceIte])
  rw [h0]
  exact finSum_ite_eq_field K i0 f

private theorem finSum_mul_delta_eq (K : FieldData) {m : Nat} (k : Fin m) (f : Fin m → K.Carrier) :
    finSum K.zero K.add (fun j => K.mul (if j = k then K.one else K.zero) (f j)) = f k := by
  have h : finSum K.zero K.add (fun j => K.mul (if j = k then K.one else K.zero) (f j)) =
      finSum K.zero K.add (fun j => if j = k then f j else K.zero) :=
    finSum_congr (fun j => by
      by_cases hjk : j = k
      · simp only [hjk, ↓reduceIte, K.one_mul]
      · simp only [hjk, ↓reduceIte, field_zero_mul])
  rw [h]
  exact finSum_ite_eq_field K k f

private theorem finSum_mul_delta_eq' (K : FieldData) {m : Nat} (k : Fin m) (f : Fin m → K.Carrier) :
    finSum K.zero K.add (fun j => K.mul (if k = j then K.one else K.zero) (f j)) = f k := by
  have h : finSum K.zero K.add (fun j => K.mul (if k = j then K.one else K.zero) (f j)) =
      finSum K.zero K.add (fun j => if k = j then f j else K.zero) :=
    finSum_congr (fun j => by
      by_cases hkj : k = j
      · simp only [hkj, ↓reduceIte, K.one_mul]
      · simp only [hkj, ↓reduceIte, field_zero_mul])
  rw [h]
  exact finSum_ite_eq'_field K k f

private theorem finSum_exists_ne_zero (K : FieldData) {m : Nat} {f : Fin m → K.Carrier}
    (h : finSum K.zero K.add f ≠ K.zero) : ∃ i : Fin m, f i ≠ K.zero := by
  induction m with
  | zero => exact absurd rfl h
  | succ k ih =>
    by_cases hlast : f (Fin.last k) = K.zero
    · simp only [finSum, hlast, field_add_zero] at h
      rcases ih h with ⟨j, hj⟩
      exact ⟨j.castSucc, hj⟩
    · exact ⟨Fin.last k, hlast⟩

private theorem falgHom_map_finSum {F : FieldData} {A B : FAlg F} (φ : FAlgHom A B)
    {m : Nat} (f : Fin m → A.Carrier) :
    φ.toFun (finSum A.zero A.add f) = finSum B.zero B.add (fun i => φ.toFun (f i)) := by
  induction m with
  | zero => exact falgHom_map_zero φ
  | succ k ih =>
    simp only [finSum, φ.map_add, ih]

private theorem act_finSum (B : GaloisBase) (g : B.G.Carrier) {m : Nat} (f : Fin m → B.Ω.Carrier) :
    B.act g (finSum B.Ω.zero B.Ω.add f) = finSum B.Ω.zero B.Ω.add (fun i => B.act g (f i)) := by
  induction m with
  | zero => simp only [finSum]; rw [← B.incl_zero, B.act_incl]
  | succ k ih => simp only [finSum, B.act_add, ih]

private theorem finSum_nat_congr {m : Nat} {f g : Fin m → Nat} (h : ∀ i, f i = g i) :
    finSum 0 Nat.add f = finSum 0 Nat.add g :=
  finSum_congr h

private theorem finSum_nat_const (m c : Nat) :
    finSum 0 Nat.add (fun _ : Fin m => c) = m * c := by
  induction m with
  | zero => exact (Nat.zero_mul c).symm
  | succ k ih =>
    change finSum 0 Nat.add (fun _ : Fin k => c) + c = (k + 1) * c
    rw [ih, Nat.succ_mul]

private theorem finSum_nat_add {m : Nat} (f g : Fin m → Nat) :
    finSum 0 Nat.add (fun i => f i + g i) = finSum 0 Nat.add f + finSum 0 Nat.add g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change finSum 0 Nat.add (fun i : Fin k => f i.castSucc + g i.castSucc) + (f (Fin.last k) + g (Fin.last k)) =
      (finSum 0 Nat.add (fun i : Fin k => f i.castSucc) + f (Fin.last k)) +
        (finSum 0 Nat.add (fun i : Fin k => g i.castSucc) + g (Fin.last k))
    rw [ih]; omega

private theorem finSum_nat_swap {m n : Nat} (f : Fin m → Fin n → Nat) :
    finSum 0 Nat.add (fun i => finSum 0 Nat.add (fun j => f i j)) =
      finSum 0 Nat.add (fun j => finSum 0 Nat.add (fun i => f i j)) := by
  induction m with
  | zero =>
    have h0 : finSum 0 Nat.add (fun _ : Fin n => 0) = 0 := by
      rw [finSum_nat_const, Nat.mul_zero]
    exact h0.symm
  | succ k ih =>
    change finSum 0 Nat.add (fun i : Fin k => finSum 0 Nat.add (fun j => f i.castSucc j)) +
        finSum 0 Nat.add (fun j => f (Fin.last k) j) =
      finSum 0 Nat.add (fun j => finSum 0 Nat.add (fun i : Fin k => f i.castSucc j) + f (Fin.last k) j)
    rw [ih, finSum_nat_add]

private theorem finSum_nat_ite_eq {m : Nat} (i0 : Fin m) (c : Nat) :
    finSum 0 Nat.add (fun i : Fin m => if i = i0 then c else 0) = c := by
  induction m with
  | zero => exact i0.elim0
  | succ k ih =>
    simp only [finSum]
    refine Fin.lastCases ?_ ?_ i0
    · rw [finSum_nat_congr (fun i => if_neg (fin_castSucc_ne_last i)), finSum_nat_const,
          Nat.mul_zero, if_pos rfl]
      exact Nat.zero_add c
    · intro j
      have h1 : finSum 0 Nat.add (fun i : Fin k => if i.castSucc = j.castSucc then c else 0) =
          finSum 0 Nat.add (fun i : Fin k => if i = j then c else 0) :=
        finSum_nat_congr (fun i => by
          by_cases h : i = j
          · subst h; simp only [↓reduceIte]
          · have hne : i.castSucc ≠ j.castSucc := fun heq => h (fin_castSucc_inj heq)
            simp only [h, hne, ↓reduceIte])
      rw [h1, ih j, if_neg (fin_castSucc_ne_last j).symm]
      exact Nat.add_zero c

/-! ## Section 2: Theorem 8.21 — Contravariant Equivalence `F ⊣ A` without Galois Theory -/

private theorem etale_pts_injective {B : GaloisBase} (A : EtaleAlg B) :
    Function.Injective A.pts := by
  intro i1 i2 h
  have hsum : finSum B.Ω.zero B.Ω.add (fun j => B.Ω.mul ((A.pts i1).toFun (A.basis j)) (A.invMat j i1)) =
      finSum B.Ω.zero B.Ω.add (fun j => B.Ω.mul ((A.pts i2).toFun (A.basis j)) (A.invMat j i1)) :=
    finSum_congr (fun j => by rw [h])
  rw [A.eval_inv_right i1 i1, A.eval_inv_right i2 i1, if_pos rfl] at hsum
  by_cases heq : i2 = i1
  · exact heq.symm
  · rw [if_neg heq] at hsum
    exact absurd hsum.symm B.Ω.zero_ne_one

private theorem etale_pts_surjective {B : GaloisBase} (A : EtaleAlg B) :
    Function.Surjective A.pts := by
  intro φ
  let u : Fin A.dim → B.Ω.Carrier := fun i =>
    finSum B.Ω.zero B.Ω.add (fun j => B.Ω.mul (A.invMat j i) (φ.toFun (A.basis j)))
  have hexp_basis : ∀ k : Fin A.dim,
      φ.toFun (A.basis k) = finSum B.Ω.zero B.Ω.add (fun i => B.Ω.mul ((A.pts i).toFun (A.basis k)) (u i)) := by
    intro k
    have h1 : finSum B.Ω.zero B.Ω.add (fun i => B.Ω.mul ((A.pts i).toFun (A.basis k)) (u i)) =
        finSum B.Ω.zero B.Ω.add (fun j =>
          B.Ω.mul (finSum B.Ω.zero B.Ω.add (fun i => B.Ω.mul (A.invMat j i) ((A.pts i).toFun (A.basis k))))
            (φ.toFun (A.basis j))) := by
      calc finSum B.Ω.zero B.Ω.add (fun i => B.Ω.mul ((A.pts i).toFun (A.basis k)) (u i))
          = finSum B.Ω.zero B.Ω.add (fun i =>
              finSum B.Ω.zero B.Ω.add (fun j =>
                B.Ω.mul ((A.pts i).toFun (A.basis k)) (B.Ω.mul (A.invMat j i) (φ.toFun (A.basis j))))) :=
            finSum_congr (fun i => finSum_mul_left_field B.Ω _ _)
        _ = finSum B.Ω.zero B.Ω.add (fun j =>
              finSum B.Ω.zero B.Ω.add (fun i =>
                B.Ω.mul ((A.pts i).toFun (A.basis k)) (B.Ω.mul (A.invMat j i) (φ.toFun (A.basis j))))) :=
            finSum_swap_field B.Ω _
        _ = finSum B.Ω.zero B.Ω.add (fun j =>
              finSum B.Ω.zero B.Ω.add (fun i =>
                B.Ω.mul (B.Ω.mul (A.invMat j i) ((A.pts i).toFun (A.basis k))) (φ.toFun (A.basis j)))) :=
            finSum_congr (fun j => finSum_congr (fun i => by
              rw [← B.Ω.mul_assoc, B.Ω.mul_comm ((A.pts i).toFun (A.basis k)) (A.invMat j i)]))
        _ = _ := finSum_congr (fun j => (finSum_mul_right_field B.Ω _ _).symm)
    rw [h1, finSum_congr (fun j => by rw [A.eval_inv_left j k])]
    exact (finSum_mul_delta_eq B.Ω k (fun j => φ.toFun (A.basis j))).symm
  have hexp : ∀ a : A.alg.Carrier,
      φ.toFun a = finSum B.Ω.zero B.Ω.add (fun i => B.Ω.mul ((A.pts i).toFun a) (u i)) := by
    intro a
    rw [← A.coord_expand a, falgHom_map_finSum]
    calc finSum B.Ω.zero B.Ω.add (fun k => φ.toFun (A.alg.smul (A.coord a k) (A.basis k)))
        = finSum B.Ω.zero B.Ω.add (fun k => B.Ω.mul (B.incl (A.coord a k)) (φ.toFun (A.basis k))) :=
          finSum_congr (fun k => φ.map_smul _ _)
      _ = finSum B.Ω.zero B.Ω.add (fun k =>
            finSum B.Ω.zero B.Ω.add (fun i =>
              B.Ω.mul (B.incl (A.coord a k)) (B.Ω.mul ((A.pts i).toFun (A.basis k)) (u i)))) :=
          finSum_congr (fun k => by rw [hexp_basis k, finSum_mul_left_field])
      _ = finSum B.Ω.zero B.Ω.add (fun i =>
            finSum B.Ω.zero B.Ω.add (fun k =>
              B.Ω.mul (B.Ω.mul (B.incl (A.coord a k)) ((A.pts i).toFun (A.basis k))) (u i))) := by
          rw [finSum_swap_field]
          exact finSum_congr (fun i => finSum_congr (fun k => (B.Ω.mul_assoc _ _ _).symm))
      _ = finSum B.Ω.zero B.Ω.add (fun i =>
            B.Ω.mul (finSum B.Ω.zero B.Ω.add (fun k => (A.pts i).toFun (A.alg.smul (A.coord a k) (A.basis k)))) (u i)) :=
          finSum_congr (fun i => by
            rw [← finSum_mul_right_field]
            congr 1
            exact finSum_congr (fun k => ((A.pts i).map_smul _ _).symm))
      _ = finSum B.Ω.zero B.Ω.add (fun i => B.Ω.mul ((A.pts i).toFun (finSum A.alg.zero A.alg.add (fun k => A.alg.smul (A.coord a k) (A.basis k)))) (u i)) :=
          finSum_congr (fun i => by rw [falgHom_map_finSum])
  have hsum_u : finSum B.Ω.zero B.Ω.add u = B.Ω.one := by
    have h1 := hexp A.alg.one
    rw [φ.map_one] at h1
    rw [finSum_congr (fun i => by rw [(A.pts i).map_one, B.Ω.one_mul])] at h1
    exact h1.symm
  have horth : ∀ i0 i1 : Fin A.dim, B.Ω.mul (u i0) (u i1) = if i0 = i1 then u i0 else B.Ω.zero := by
    intro i0 i1
    have hway1 : finSum B.Ω.zero B.Ω.add (fun j =>
        finSum B.Ω.zero B.Ω.add (fun j' =>
          B.Ω.mul (B.Ω.mul (A.invMat j i0) (A.invMat j' i1)) (φ.toFun (A.alg.mul (A.basis j) (A.basis j'))))) =
        B.Ω.mul (u i0) (u i1) := by
      calc _ = finSum B.Ω.zero B.Ω.add (fun j =>
            finSum B.Ω.zero B.Ω.add (fun j' =>
              B.Ω.mul (B.Ω.mul (A.invMat j i0) (φ.toFun (A.basis j)))
                (B.Ω.mul (A.invMat j' i1) (φ.toFun (A.basis j'))))) :=
            finSum_congr (fun j => finSum_congr (fun j' => by
              rw [φ.map_mul, B.Ω.mul_assoc, ← B.Ω.mul_assoc (A.invMat j' i1),
                  B.Ω.mul_comm (A.invMat j' i1) (φ.toFun (A.basis j)),
                  B.Ω.mul_assoc (φ.toFun (A.basis j)), ← B.Ω.mul_assoc]))
        _ = finSum B.Ω.zero B.Ω.add (fun j =>
              B.Ω.mul (B.Ω.mul (A.invMat j i0) (φ.toFun (A.basis j))) (u i1)) :=
            finSum_congr (fun j => (finSum_mul_left_field B.Ω _ _).symm)
        _ = B.Ω.mul (u i0) (u i1) := (finSum_mul_right_field B.Ω _ _).symm
    have hway2 : finSum B.Ω.zero B.Ω.add (fun j =>
        finSum B.Ω.zero B.Ω.add (fun j' =>
          B.Ω.mul (B.Ω.mul (A.invMat j i0) (A.invMat j' i1)) (φ.toFun (A.alg.mul (A.basis j) (A.basis j'))))) =
        if i0 = i1 then u i0 else B.Ω.zero := by
      calc _ = finSum B.Ω.zero B.Ω.add (fun j =>
            finSum B.Ω.zero B.Ω.add (fun j' =>
              finSum B.Ω.zero B.Ω.add (fun i =>
                B.Ω.mul (B.Ω.mul (A.invMat j i0) (A.invMat j' i1))
                  (B.Ω.mul (B.Ω.mul ((A.pts i).toFun (A.basis j)) ((A.pts i).toFun (A.basis j'))) (u i))))) :=
            finSum_congr (fun j => finSum_congr (fun j' => by
              rw [hexp (A.alg.mul (A.basis j) (A.basis j')), finSum_mul_left_field]
              exact finSum_congr (fun i => by rw [(A.pts i).map_mul])))
        _ = finSum B.Ω.zero B.Ω.add (fun j =>
              finSum B.Ω.zero B.Ω.add (fun i =>
                finSum B.Ω.zero B.Ω.add (fun j' =>
                  B.Ω.mul (B.Ω.mul (A.invMat j i0) ((A.pts i).toFun (A.basis j)))
                    (B.Ω.mul (B.Ω.mul (A.invMat j' i1) ((A.pts i).toFun (A.basis j'))) (u i))))) :=
            finSum_congr (fun j => (finSum_swap_field B.Ω _).trans (finSum_congr (fun i => finSum_congr (fun j' => by
              rw [B.Ω.mul_assoc (A.invMat j i0), B.Ω.mul_assoc (A.invMat j i0),
                  ← B.Ω.mul_assoc (A.invMat j' i1), ← B.Ω.mul_assoc (A.invMat j' i1),
                  B.Ω.mul_comm (A.invMat j' i1) ((A.pts i).toFun (A.basis j)),
                  B.Ω.mul_assoc ((A.pts i).toFun (A.basis j)),
                  B.Ω.mul_assoc ((A.pts i).toFun (A.basis j)),
                  ← B.Ω.mul_assoc (A.invMat j i0)]))))
        _ = finSum B.Ω.zero B.Ω.add (fun i =>
              finSum B.Ω.zero B.Ω.add (fun j =>
                B.Ω.mul (B.Ω.mul (A.invMat j i0) ((A.pts i).toFun (A.basis j)))
                  (B.Ω.mul (finSum B.Ω.zero B.Ω.add (fun j' => B.Ω.mul ((A.pts i).toFun (A.basis j')) (A.invMat j' i1))) (u i)))) := by
            rw [finSum_swap_field]
            exact finSum_congr (fun i => finSum_congr (fun j => by
              rw [← finSum_mul_left_field, ← finSum_mul_right_field]
              congr 2
              exact finSum_congr (fun j' => B.Ω.mul_comm _ _)))
        _ = finSum B.Ω.zero B.Ω.add (fun i =>
              B.Ω.mul (finSum B.Ω.zero B.Ω.add (fun j => B.Ω.mul ((A.pts i).toFun (A.basis j)) (A.invMat j i0)))
                (B.Ω.mul (if i = i1 then B.Ω.one else B.Ω.zero) (u i))) :=
            finSum_congr (fun i => by
              rw [A.eval_inv_right i i1, ← finSum_mul_right_field]
              congr 1
              exact finSum_congr (fun j => B.Ω.mul_comm _ _))
        _ = finSum B.Ω.zero B.Ω.add (fun i =>
              if i = i1 then B.Ω.mul (if i = i0 then B.Ω.one else B.Ω.zero) (u i) else B.Ω.zero) :=
            finSum_congr (fun i => by
              rw [A.eval_inv_right i i0]
              by_cases h1 : i = i1
              · simp only [h1, ↓reduceIte, B.Ω.one_mul]
              · simp only [h1, ↓reduceIte, field_zero_mul, field_mul_zero])
        _ = B.Ω.mul (if i1 = i0 then B.Ω.one else B.Ω.zero) (u i1) :=
            finSum_ite_eq_field B.Ω i1 (fun i => B.Ω.mul (if i = i0 then B.Ω.one else B.Ω.zero) (u i))
        _ = if i0 = i1 then u i0 else B.Ω.zero := by
            by_cases h : i0 = i1
            · subst h; simp only [↓reduceIte, B.Ω.one_mul]
            · have h' : i1 ≠ i0 := fun heq => h heq.symm
              simp only [h, h', ↓reduceIte, field_zero_mul]
    exact hway1.symm.trans hway2
  have hne0 : finSum B.Ω.zero B.Ω.add u ≠ B.Ω.zero := by
    rw [hsum_u]; exact B.Ω.zero_ne_one.symm
  rcases finSum_exists_ne_zero B.Ω hne0 with ⟨i0, hi0⟩
  have hu1 : u i0 = B.Ω.one := by
    have hidem : B.Ω.mul (u i0) (u i0) = u i0 := by
      have h := horth i0 i0; rw [if_pos rfl] at h; exact h
    rcases field_idem_zero_or_one B.Ω (u i0) hidem with h0 | h1
    · exact absurd h0 hi0
    · exact h1
  have hu0 : ∀ i : Fin A.dim, i ≠ i0 → u i = B.Ω.zero := by
    intro i hne
    have h := horth i i0
    rw [if_neg hne, hu1, field_mul_one] at h
    exact h
  refine ⟨i0, falgHom_ext (fun a => ?_)⟩
  rw [hexp a]
  have hsum : finSum B.Ω.zero B.Ω.add (fun i => B.Ω.mul ((A.pts i).toFun a) (u i)) =
      finSum B.Ω.zero B.Ω.add (fun i => if i = i0 then (A.pts i).toFun a else B.Ω.zero) :=
    finSum_congr (fun i => by
      by_cases h : i = i0
      · subst h; simp only [↓reduceIte, hu1, field_mul_one]
      · simp only [h, ↓reduceIte, hu0 i h, field_mul_zero])
  rw [hsum]
  exact (finSum_ite_eq_field B.Ω i0 (fun i => (A.pts i).toFun a)).symm

private theorem etale_pts_bijective {B : GaloisBase} (A : EtaleAlg B) :
    Function.Bijective A.pts :=
  ⟨etale_pts_injective A, etale_pts_surjective A⟩

private theorem eta_bijective {B : GaloisBase} (A : EtaleAlg B) :
    Function.Bijective (eta B A.alg).toFun := by
  constructor
  · -- Injective
    intro a1 a2 h
    have hpts : ∀ i : Fin A.dim, (A.pts i).toFun a1 = (A.pts i).toFun a2 := fun i =>
      congrArg (fun f => f.toFun (A.pts i)) h
    have hcoord : ∀ j : Fin A.dim, A.coord a1 j = A.coord a2 j := by
      intro j
      have hcalc : ∀ a : A.alg.Carrier,
          finSum B.Ω.zero B.Ω.add (fun i => B.Ω.mul (A.invMat j i) ((A.pts i).toFun a)) =
            B.incl (A.coord a j) := by
        intro a
        calc _ = finSum B.Ω.zero B.Ω.add (fun i =>
              B.Ω.mul (A.invMat j i)
                (finSum B.Ω.zero B.Ω.add (fun k => B.Ω.mul (B.incl (A.coord a k)) ((A.pts i).toFun (A.basis k))))) :=
              finSum_congr (fun i => by
                conv => lhs; rw [← A.coord_expand a, falgHom_map_finSum]
                congr 1; exact finSum_congr (fun k => (A.pts i).map_smul _ _))
          _ = finSum B.Ω.zero B.Ω.add (fun k =>
                B.Ω.mul (finSum B.Ω.zero B.Ω.add (fun i => B.Ω.mul (A.invMat j i) ((A.pts i).toFun (A.basis k))))
                  (B.incl (A.coord a k))) := by
              rw [finSum_congr (fun i => finSum_mul_left_field B.Ω _ _), finSum_swap_field]
              exact finSum_congr (fun k => by
                rw [finSum_mul_right_field]
                exact finSum_congr (fun i => by
                  rw [← B.Ω.mul_assoc, B.Ω.mul_comm (A.invMat j i) (B.incl (A.coord a k)),
                      B.Ω.mul_assoc, B.Ω.mul_comm (B.incl (A.coord a k))]))
          _ = B.incl (A.coord a j) := by
              rw [finSum_congr (fun k => by rw [A.eval_inv_left j k])]
              exact finSum_mul_delta_eq' B.Ω j (fun k => B.incl (A.coord a k))
      apply incl_inj B
      rw [← hcalc a1, ← hcalc a2]
      exact finSum_congr (fun i => by rw [hpts i])
    rw [← A.coord_expand a1, ← A.coord_expand a2]
    exact finSum_congr (fun j => by rw [hcoord j])
  · -- Surjective
    intro f
    let d : Fin A.dim → B.Ω.Carrier := fun j =>
      finSum B.Ω.zero B.Ω.add (fun i => B.Ω.mul (A.invMat j i) (f.toFun (A.pts i)))
    have hd_eval : ∀ i : Fin A.dim,
        finSum B.Ω.zero B.Ω.add (fun j => B.Ω.mul ((A.pts i).toFun (A.basis j)) (d j)) =
          f.toFun (A.pts i) := by
      intro i
      calc _ = finSum B.Ω.zero B.Ω.add (fun j =>
            finSum B.Ω.zero B.Ω.add (fun i' =>
              B.Ω.mul ((A.pts i).toFun (A.basis j)) (B.Ω.mul (A.invMat j i') (f.toFun (A.pts i'))))) :=
            finSum_congr (fun j => finSum_mul_left_field B.Ω _ _)
        _ = finSum B.Ω.zero B.Ω.add (fun i' =>
              B.Ω.mul (finSum B.Ω.zero B.Ω.add (fun j => B.Ω.mul ((A.pts i).toFun (A.basis j)) (A.invMat j i')))
                (f.toFun (A.pts i'))) := by
            rw [finSum_swap_field]
            exact finSum_congr (fun i' => by
              rw [finSum_mul_right_field]
              exact finSum_congr (fun j => (B.Ω.mul_assoc _ _ _).symm))
        _ = f.toFun (A.pts i) := by
            rw [finSum_congr (fun i' => by rw [A.eval_inv_right i i'])]
            exact finSum_mul_delta_eq' B.Ω i (fun i' => f.toFun (A.pts i'))
    have hd_inv : ∀ (g : B.G.Carrier) (k : Fin A.dim), B.act g (d k) = d k := by
      intro g k
      have hact_eval : ∀ i : Fin A.dim,
          finSum B.Ω.zero B.Ω.add (fun j => B.Ω.mul ((A.pts i).toFun (A.basis j)) (B.act g (d j))) =
            f.toFun (A.pts i) := by
        intro i
        rcases etale_pts_surjective A ((FObj B A.alg).act (B.G.inv g) (A.pts i)) with ⟨i', hi'⟩
        have hstep : ∀ j, (A.pts i).toFun (A.basis j) = B.act g ((A.pts i').toFun (A.basis j)) := by
          intro j
          have h0 : (A.pts i').toFun (A.basis j) = B.act (B.G.inv g) ((A.pts i).toFun (A.basis j)) :=
            congrArg (fun φ => φ.toFun (A.basis j)) hi'
          rw [h0, ← B.act_mul, group_mul_right_inv, B.act_one]
        calc _ = finSum B.Ω.zero B.Ω.add (fun j => B.act g (B.Ω.mul ((A.pts i').toFun (A.basis j)) (d j))) :=
              finSum_congr (fun j => by rw [hstep j, B.act_mul_ring])
          _ = B.act g (finSum B.Ω.zero B.Ω.add (fun j => B.Ω.mul ((A.pts i').toFun (A.basis j)) (d j))) :=
              (act_finSum B g _).symm
          _ = B.act g (f.toFun (A.pts i')) := by rw [hd_eval i']
          _ = B.act g (f.toFun ((FObj B A.alg).act (B.G.inv g) (A.pts i))) := by rw [hi']
          _ = f.toFun (A.pts i) := by
              have hf := f.map_act (B.G.inv g) (A.pts i)
              rw [hf]
              change B.act g (B.act (B.G.inv g) (f.toFun (A.pts i))) = f.toFun (A.pts i)
              rw [← B.act_mul, group_mul_right_inv, B.act_one]
      have hmul : ∀ v : Fin A.dim → B.Ω.Carrier,
          finSum B.Ω.zero B.Ω.add (fun i =>
            B.Ω.mul (A.invMat k i) (finSum B.Ω.zero B.Ω.add (fun j => B.Ω.mul ((A.pts i).toFun (A.basis j)) (v j)))) =
          v k := by
        intro v
        calc _ = finSum B.Ω.zero B.Ω.add (fun j =>
              B.Ω.mul (finSum B.Ω.zero B.Ω.add (fun i => B.Ω.mul (A.invMat k i) ((A.pts i).toFun (A.basis j)))) (v j)) := by
              rw [finSum_congr (fun i => finSum_mul_left_field B.Ω _ _), finSum_swap_field]
              exact finSum_congr (fun j => by
                rw [finSum_mul_right_field]
                exact finSum_congr (fun i => (B.Ω.mul_assoc _ _ _).symm))
          _ = v k := by
              rw [finSum_congr (fun j => by rw [A.eval_inv_left k j])]
              exact finSum_mul_delta_eq' B.Ω k v
      rw [← hmul (fun j => B.act g (d j)), finSum_congr (fun i => by rw [hact_eval i])]
    have hc_ex : ∀ j : Fin A.dim, ∃ c : B.F.Carrier, B.incl c = d j := fun j =>
      (B.fixed_eq_F (d j)).mp (fun g => hd_inv g j)
    let c : Fin A.dim → B.F.Carrier := fun j => Classical.choose (hc_ex j)
    have hc : ∀ j : Fin A.dim, B.incl (c j) = d j := fun j => Classical.choose_spec (hc_ex j)
    let a : A.alg.Carrier := finSum A.alg.zero A.alg.add (fun j => A.alg.smul (c j) (A.basis j))
    refine ⟨a, gsetHom_ext (fun φ => ?_)⟩
    rcases etale_pts_surjective A φ with ⟨i, hi⟩
    subst hi
    change (A.pts i).toFun a = f.toFun (A.pts i)
    rw [falgHom_map_finSum]
    have hsmul : finSum B.Ω.zero B.Ω.add (fun j => (A.pts i).toFun (A.alg.smul (c j) (A.basis j))) =
        finSum B.Ω.zero B.Ω.add (fun j => B.Ω.mul ((A.pts i).toFun (A.basis j)) (d j)) :=
      finSum_congr (fun j => by
        rw [(A.pts i).map_smul]
        change B.Ω.mul (B.incl (c j)) ((A.pts i).toFun (A.basis j)) = _
        rw [hc j, B.Ω.mul_comm])
    rw [hsmul]
    exact hd_eval i

private theorem AObj_etale_and_eps {B : GaloisBase} (S : FinGSet B.G) :
    (∃ E : EtaleAlg B, E.alg = AObj B S.toGSet ∧ E.dim = S.card) ∧
    Function.Bijective (eps B S.toGSet).toFun := by
  rcases B.descent S with ⟨basisFn, invMat, hact, hright, hleft⟩
  let basisHom : Fin S.card → (AObj B S.toGSet).Carrier := fun j =>
    { toFun := basisFn j
      map_act := fun g i => hact j g i }
  have hd_inv : ∀ (f : (AObj B S.toGSet).Carrier) (g : B.G.Carrier) (k : Fin S.card),
      B.act g (finSum B.Ω.zero B.Ω.add (fun i => B.Ω.mul (invMat k i) (f.toFun i))) =
        finSum B.Ω.zero B.Ω.add (fun i => B.Ω.mul (invMat k i) (f.toFun i)) := by
    intro f g k
    let d : Fin S.card → B.Ω.Carrier := fun j =>
      finSum B.Ω.zero B.Ω.add (fun i => B.Ω.mul (invMat j i) (f.toFun i))
    have hd_eval : ∀ i : Fin S.card,
        finSum B.Ω.zero B.Ω.add (fun j => B.Ω.mul (basisFn j i) (d j)) = f.toFun i := by
      intro i
      calc _ = finSum B.Ω.zero B.Ω.add (fun i' =>
            B.Ω.mul (finSum B.Ω.zero B.Ω.add (fun j => B.Ω.mul (basisFn j i) (invMat j i'))) (f.toFun i')) := by
            rw [finSum_congr (fun j => finSum_mul_left_field B.Ω _ _), finSum_swap_field]
            exact finSum_congr (fun i' => by
              rw [finSum_mul_right_field]
              exact finSum_congr (fun j => (B.Ω.mul_assoc _ _ _).symm))
        _ = f.toFun i := by
            rw [finSum_congr (fun i' => by rw [hright i i'])]
            exact finSum_mul_delta_eq' B.Ω i (fun i' => f.toFun i')
    have hact_eval : ∀ i : Fin S.card,
        finSum B.Ω.zero B.Ω.add (fun j => B.Ω.mul (basisFn j i) (B.act g (d j))) = f.toFun i := by
      intro i
      let i' := S.act (B.G.inv g) i
      have hstep : ∀ j, basisFn j i = B.act g (basisFn j i') := by
        intro j
        rw [hact j (B.G.inv g) i, ← B.act_mul, group_mul_right_inv, B.act_one]
      calc _ = finSum B.Ω.zero B.Ω.add (fun j => B.act g (B.Ω.mul (basisFn j i') (d j))) :=
            finSum_congr (fun j => by rw [hstep j, B.act_mul_ring])
        _ = B.act g (finSum B.Ω.zero B.Ω.add (fun j => B.Ω.mul (basisFn j i') (d j))) :=
            (act_finSum B g _).symm
        _ = B.act g (f.toFun i') := by rw [hd_eval i']
        _ = f.toFun i := by
            rw [f.map_act]
            change B.act g (B.act (B.G.inv g) (f.toFun i)) = f.toFun i
            rw [← B.act_mul, group_mul_right_inv, B.act_one]
    have hmul : ∀ v : Fin S.card → B.Ω.Carrier,
        finSum B.Ω.zero B.Ω.add (fun i =>
          B.Ω.mul (invMat k i) (finSum B.Ω.zero B.Ω.add (fun j => B.Ω.mul (basisFn j i) (v j)))) = v k := by
      intro v
      calc _ = finSum B.Ω.zero B.Ω.add (fun j =>
            B.Ω.mul (finSum B.Ω.zero B.Ω.add (fun i => B.Ω.mul (invMat k i) (basisFn j i))) (v j)) := by
            rw [finSum_congr (fun i => finSum_mul_left_field B.Ω _ _), finSum_swap_field]
            exact finSum_congr (fun j => by
              rw [finSum_mul_right_field]
              exact finSum_congr (fun i => (B.Ω.mul_assoc _ _ _).symm))
        _ = v k := by
            rw [finSum_congr (fun j => by rw [hleft k j])]
            exact finSum_mul_delta_eq' B.Ω k v
    exact (hmul (fun j => B.act g (d j))).symm.trans (finSum_congr (fun i => by rw [hact_eval i]))
  have hc_ex : ∀ (f : (AObj B S.toGSet).Carrier) (j : Fin S.card),
      ∃ c : B.F.Carrier, B.incl c = finSum B.Ω.zero B.Ω.add (fun i => B.Ω.mul (invMat j i) (f.toFun i)) :=
    fun f j => (B.fixed_eq_F _).mp (fun g => hd_inv f g j)
  let coordFn : (AObj B S.toGSet).Carrier → Fin S.card → B.F.Carrier :=
    fun f j => Classical.choose (hc_ex f j)
  have hcoord : ∀ f j, B.incl (coordFn f j) =
      finSum B.Ω.zero B.Ω.add (fun i => B.Ω.mul (invMat j i) (f.toFun i)) :=
    fun f j => Classical.choose_spec (hc_ex f j)
  have hfinSum_eval : ∀ (m : Nat) (g : Fin m → (AObj B S.toGSet).Carrier) (i : Fin S.card),
      (finSum (AObj B S.toGSet).zero (AObj B S.toGSet).add g).toFun i =
        finSum B.Ω.zero B.Ω.add (fun k => (g k).toFun i) := by
    intro m g i
    induction m with
    | zero => rfl
    | succ k ih =>
      simp only [finSum]
      exact congrArg (fun z => B.Ω.add z ((g (Fin.last k)).toFun i)) (ih (fun j => g j.castSucc))
  let E : EtaleAlg B :=
    { alg := AObj B S.toGSet
      dim := S.card
      basis := basisHom
      coord := coordFn
      coord_expand := fun f => gsetHom_ext (fun i => by
        rw [hfinSum_eval]
        calc _ = finSum B.Ω.zero B.Ω.add (fun j =>
              B.Ω.mul (basisFn j i) (finSum B.Ω.zero B.Ω.add (fun i' => B.Ω.mul (invMat j i') (f.toFun i')))) :=
              finSum_congr (fun j => by
                change B.Ω.mul (B.incl (coordFn f j)) (basisFn j i) = _
                rw [hcoord f j, B.Ω.mul_comm])
          _ = finSum B.Ω.zero B.Ω.add (fun i' =>
                B.Ω.mul (finSum B.Ω.zero B.Ω.add (fun j => B.Ω.mul (basisFn j i) (invMat j i'))) (f.toFun i')) := by
              rw [finSum_congr (fun j => finSum_mul_left_field B.Ω _ _), finSum_swap_field]
              exact finSum_congr (fun i' => by
                rw [finSum_mul_right_field]
                exact finSum_congr (fun j => (B.Ω.mul_assoc _ _ _).symm))
          _ = f.toFun i := by
              rw [finSum_congr (fun i' => by rw [hright i i'])]
              exact finSum_mul_delta_eq' B.Ω i (fun i' => f.toFun i'))
      coord_unique := fun c j => by
        apply incl_inj B
        rw [hcoord]
        calc _ = finSum B.Ω.zero B.Ω.add (fun i =>
              B.Ω.mul (invMat j i) (finSum B.Ω.zero B.Ω.add (fun k => B.Ω.mul (B.incl (c k)) (basisFn k i)))) :=
              finSum_congr (fun i => by rw [hfinSum_eval]; rfl)
          _ = finSum B.Ω.zero B.Ω.add (fun k =>
                B.Ω.mul (finSum B.Ω.zero B.Ω.add (fun i => B.Ω.mul (invMat j i) (basisFn k i))) (B.incl (c k))) := by
              rw [finSum_congr (fun i => finSum_mul_left_field B.Ω _ _), finSum_swap_field]
              exact finSum_congr (fun k => by
                rw [finSum_mul_right_field]
                exact finSum_congr (fun i => by
                  rw [← B.Ω.mul_assoc, B.Ω.mul_comm (invMat j i) (B.incl (c k)),
                      B.Ω.mul_assoc, B.Ω.mul_comm (B.incl (c k))]))
          _ = B.incl (c j) := by
              rw [finSum_congr (fun k => by rw [hleft j k])]
              exact finSum_mul_delta_eq' B.Ω j (fun k => B.incl (c k))
      pts := (eps B S.toGSet).toFun
      invMat := invMat
      eval_inv_right := hright
      eval_inv_left := hleft }
  exact ⟨⟨E, rfl, rfl⟩, etale_pts_bijective E⟩

/-! ## Section 3: Deducing the Fundamental Theorem of Galois Theory from Theorem 8.21 -/

private theorem connected_iff_transitive {B : GaloisBase} (A : EtaleAlg B) :
    IsConnectedFAlg A.alg ↔ IsTransitiveGSet (FObj B A.alg) := by
  classical
  constructor
  · rintro ⟨h01, hidem⟩
    have hdim_pos : 0 < A.dim := by
      cases h : A.dim with
      | zero =>
        exfalso
        apply h01
        have h1 := A.coord_expand A.alg.one
        have h0 : ∀ {n : Nat} (f : Fin n → A.alg.Carrier), n = 0 → finSum A.alg.zero A.alg.add f = A.alg.zero := by
          intro n f hn; subst hn; rfl
        exact (h0 _ h).symm.trans h1
      | succ k => exact Nat.zero_lt_succ k
    refine ⟨⟨A.pts ⟨0, hdim_pos⟩⟩, fun φ ψ => ?_⟩
    let ind : (AObj B (FObj B A.alg)).Carrier :=
      { toFun := fun χ => if ∃ g : B.G.Carrier, (FObj B A.alg).act g φ = χ then B.Ω.one else B.Ω.zero
        map_act := fun g χ => by
          change (if ∃ h, (FObj B A.alg).act h φ = (FObj B A.alg).act g χ then B.Ω.one else B.Ω.zero) =
            B.act g (if ∃ h, (FObj B A.alg).act h φ = χ then B.Ω.one else B.Ω.zero)
          have hiff : (∃ h, (FObj B A.alg).act h φ = (FObj B A.alg).act g χ) ↔
              (∃ h, (FObj B A.alg).act h φ = χ) := by
            constructor
            · rintro ⟨h, hh⟩
              refine ⟨B.G.mul (B.G.inv g) h, ?_⟩
              rw [(FObj B A.alg).act_mul, hh, ← (FObj B A.alg).act_mul, B.G.mul_left_inv, (FObj B A.alg).act_one]
            · rintro ⟨h, hh⟩
              refine ⟨B.G.mul g h, ?_⟩
              rw [(FObj B A.alg).act_mul, hh]
          by_cases h : ∃ h', (FObj B A.alg).act h' φ = χ
          · rw [if_pos (hiff.mpr h), if_pos h, ← B.incl_one, B.act_incl]
          · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, ← B.incl_zero, B.act_incl] }
    rcases (eta_bijective A).2 ind with ⟨e, he⟩
    have he_idem : A.alg.mul e e = e := by
      apply (eta_bijective A).1
      rw [(eta B A.alg).map_mul, he]
      apply gsetHom_ext
      intro χ
      change B.Ω.mul (ind.toFun χ) (ind.toFun χ) = ind.toFun χ
      by_cases h : ∃ g, (FObj B A.alg).act g φ = χ
      · simp only [ind, h, ↓reduceIte, B.Ω.one_mul]
      · simp only [ind, h, ↓reduceIte, field_zero_mul]
    have he_ne_zero : e ≠ A.alg.zero := by
      intro h0
      rw [h0, falgHom_map_zero] at he
      have hφ := congrArg (fun f => f.toFun φ) he
      have hex : ∃ g, (FObj B A.alg).act g φ = φ := ⟨B.G.one, (FObj B A.alg).act_one φ⟩
      change B.Ω.zero = if ∃ g, (FObj B A.alg).act g φ = φ then B.Ω.one else B.Ω.zero at hφ
      rw [if_pos hex] at hφ
      exact B.Ω.zero_ne_one hφ
    have he_one : e = A.alg.one := by
      rcases hidem e he_idem with h0 | h1
      · exact absurd h0 he_ne_zero
      · exact h1
    rw [he_one, (eta B A.alg).map_one] at he
    have hψ := congrArg (fun f => f.toFun ψ) he
    change B.Ω.one = if ∃ g, (FObj B A.alg).act g φ = ψ then B.Ω.one else B.Ω.zero at hψ
    by_contra hno
    rw [if_neg hno] at hψ
    exact B.Ω.zero_ne_one hψ.symm
  · rintro ⟨⟨φ0⟩, htrans⟩
    let φ : FAlgHom A.alg B.ΩAlg := φ0
    refine ⟨?_, ?_⟩
    · intro h01
      have h := congrArg φ.toFun h01
      rw [falgHom_map_zero φ, φ.map_one] at h
      exact B.Ω.zero_ne_one h
    · intro e he
      have hφ0 : B.Ω.mul (φ.toFun e) (φ.toFun e) = φ.toFun e := by
        change B.ΩAlg.mul (φ.toFun e) (φ.toFun e) = φ.toFun e
        rw [← φ.map_mul, he]
      rcases field_idem_zero_or_one B.Ω (φ0.toFun e) hφ0 with h0 | h1
      · left
        apply (eta_bijective A).1
        rw [falgHom_map_zero]
        apply gsetHom_ext
        intro ψ
        rcases htrans φ0 ψ with ⟨g, rfl⟩
        change B.act g (φ0.toFun e) = B.Ω.zero
        rw [h0, ← B.incl_zero, B.act_incl]
      · right
        apply (eta_bijective A).1
        rw [(eta B A.alg).map_one]
        apply gsetHom_ext
        intro ψ
        rcases htrans φ0 ψ with ⟨g, rfl⟩
        change B.act g (φ0.toFun e) = B.Ω.one
        rw [h1, ← B.incl_one, B.act_incl]

/-! ### Left Coset `FinGSet` and Lagrange Counting -/

private def sameCoset {G : FinGroup} (H : Subgroup G) (a b : G.Carrier) : Bool :=
  H.mem (G.mul (G.inv a) b)

private theorem sameCoset_refl {G : FinGroup} (H : Subgroup G) (a : G.Carrier) :
    sameCoset H a a = true := by
  unfold sameCoset; rw [G.mul_left_inv]; exact H.mem_one

private theorem sameCoset_symm {G : FinGroup} (H : Subgroup G) {a b : G.Carrier}
    (h : sameCoset H a b = true) : sameCoset H b a = true := by
  unfold sameCoset at *
  have hi := H.mem_inv _ h
  rw [group_inv_mul, group_inv_inv] at hi
  exact hi

private theorem sameCoset_trans {G : FinGroup} (H : Subgroup G) {a b c : G.Carrier}
    (h1 : sameCoset H a b = true) (h2 : sameCoset H b c = true) : sameCoset H a c = true := by
  unfold sameCoset at *
  have hm := H.mem_mul _ _ h1 h2
  rw [G.mul_assoc, ← G.mul_assoc b (G.inv b) c, group_mul_right_inv, G.one_mul] at hm
  exact hm

private theorem sameCoset_mul_left {G : FinGroup} (H : Subgroup G) (g a b : G.Carrier)
    (h : sameCoset H a b = true) : sameCoset H (G.mul g a) (G.mul g b) = true := by
  unfold sameCoset at *
  rw [group_inv_mul, G.mul_assoc, ← G.mul_assoc (G.inv g) g b, G.mul_left_inv, G.one_mul]
  exact h

/-- Canonical minimum-index representative of the left coset `a H` in `Fin G.order`. -/
private def cosetMinIdx {G : FinGroup} (H : Subgroup G) (a : G.Carrier) : Fin G.order :=
  let rec go : (k : Nat) → k ≤ G.order → Fin G.order
    | 0, _ => G.toFin a
    | k + 1, hk =>
      let prev := go k (Nat.le_of_lt hk)
      if sameCoset H a (G.toFin.symm ⟨k, hk⟩) = true then
        if k < prev.val then ⟨k, hk⟩ else prev
      else prev
  go G.order (Nat.le_refl _)

private theorem cosetMinIdx_spec {G : FinGroup} (H : Subgroup G) (a : G.Carrier) :
    sameCoset H a (G.toFin.symm (cosetMinIdx H a)) = true ∧
    ∀ j : Fin G.order, sameCoset H a (G.toFin.symm j) = true → (cosetMinIdx H a).val ≤ j.val := by
  suffices hgo : ∀ (k : Nat) (hk : k ≤ G.order),
      sameCoset H a (G.toFin.symm (cosetMinIdx.go H a k hk)) = true ∧
      (cosetMinIdx.go H a k hk).val ≤ (G.toFin a).val ∧
      ∀ j : Fin G.order, j.val < k → sameCoset H a (G.toFin.symm j) = true →
        (cosetMinIdx.go H a k hk).val ≤ j.val by
    rcases hgo G.order (Nat.le_refl _) with ⟨h1, _, h3⟩
    exact ⟨h1, fun j hj => h3 j j.isLt hj⟩
  intro k hk
  induction k with
  | zero =>
    refine ⟨?_, Nat.le_refl _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    simp only [cosetMinIdx.go, Equiv.symm_apply_apply]
    exact sameCoset_refl H a
  | succ k' ih =>
    rcases ih (Nat.le_of_lt hk) with ⟨h1, h2, h3⟩
    simp only [cosetMinIdx.go]
    split
    · next hsc =>
      split
      · next hlt =>
        refine ⟨hsc, Nat.le_trans (Nat.le_of_lt hlt) h2, fun j hj hjsc => ?_⟩
        by_cases hjk : j.val < k'
        · exact Nat.le_trans (Nat.le_of_lt hlt) (h3 j hjk hjsc)
        · change k' ≤ j.val; omega
      · next hnlt =>
        refine ⟨h1, h2, fun j hj hjsc => ?_⟩
        by_cases hjk : j.val < k'
        · exact h3 j hjk hjsc
        · exact Nat.le_trans (Nat.le_of_not_lt hnlt) (Nat.le_of_not_lt hjk)
    · next hnsc =>
      refine ⟨h1, h2, fun j hj hjsc => ?_⟩
      by_cases hjk : j.val < k'
      · exact h3 j hjk hjsc
      · have hjeq : j = ⟨k', hk⟩ := Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp hj) (Nat.le_of_not_lt hjk))
        rw [hjeq] at hjsc
        exact absurd hjsc hnsc

private theorem cosetMinIdx_eq_of_sameCoset {G : FinGroup} (H : Subgroup G) {a b : G.Carrier}
    (h : sameCoset H a b = true) : cosetMinIdx H a = cosetMinIdx H b := by
  rcases cosetMinIdx_spec H a with ⟨ha1, ha2⟩
  rcases cosetMinIdx_spec H b with ⟨hb1, hb2⟩
  apply Fin.ext
  have hle1 : (cosetMinIdx H a).val ≤ (cosetMinIdx H b).val :=
    ha2 (cosetMinIdx H b) (sameCoset_trans H h hb1)
  have hle2 : (cosetMinIdx H b).val ≤ (cosetMinIdx H a).val :=
    hb2 (cosetMinIdx H a) (sameCoset_trans H (sameCoset_symm H h) ha1)
  omega

private theorem sameCoset_of_cosetMinIdx_eq {G : FinGroup} (H : Subgroup G) {a b : G.Carrier}
    (h : cosetMinIdx H a = cosetMinIdx H b) : sameCoset H a b = true := by
  have ha := (cosetMinIdx_spec H a).1
  have hb := (cosetMinIdx_spec H b).1
  rw [h] at ha
  exact sameCoset_trans H ha (sameCoset_symm H hb)

private def isCanonicalRep {G : FinGroup} (H : Subgroup G) (i : Fin G.order) : Bool :=
  decide (cosetMinIdx H (G.toFin.symm i) = i)

private def canonRepsList {G : FinGroup} (H : Subgroup G) : List (Fin G.order) :=
  (List.finRange G.order).filter (isCanonicalRep H)

private theorem mem_canonRepsList {G : FinGroup} (H : Subgroup G) (i : Fin G.order) :
    i ∈ canonRepsList H ↔ cosetMinIdx H (G.toFin.symm i) = i := by
  simp only [canonRepsList, List.mem_filter, List.mem_finRange, true_and, isCanonicalRep, decide_eq_true_eq]

private theorem cosetMinIdx_mem_canonRepsList {G : FinGroup} (H : Subgroup G) (a : G.Carrier) :
    cosetMinIdx H a ∈ canonRepsList H := by
  rw [mem_canonRepsList]
  exact cosetMinIdx_eq_of_sameCoset H (sameCoset_symm H (cosetMinIdx_spec H a).1)

private theorem nodup_canonRepsList {G : FinGroup} (H : Subgroup G) :
    (canonRepsList H).Nodup :=
  (List.nodup_finRange G.order).filter _

private def indexOfList {α : Type} [DecidableEq α] : (l : List α) → (x : α) → x ∈ l → Fin l.length
  | [], _, h => absurd h (List.not_mem_nil)
  | a :: t, x, h =>
    if hx : a = x then ⟨0, Nat.zero_lt_succ _⟩
    else
      have ht : x ∈ t := by
        rcases List.mem_cons.mp h with rfl | ht
        · exact absurd rfl hx
        · exact ht
      (indexOfList t x ht).succ

private theorem get_indexOfList {α : Type} [DecidableEq α] (l : List α) (x : α) (hx : x ∈ l) :
    l[indexOfList l x hx] = x := by
  induction l with
  | nil => exact absurd hx List.not_mem_nil
  | cons a t ih =>
    simp only [indexOfList]
    split
    · next h => exact h
    · next h => exact ih _

private theorem indexOfList_get {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup)
    (i : Fin l.length) (hmem : l[i] ∈ l) : indexOfList l l[i] hmem = i := by
  induction l with
  | nil => exact i.elim0
  | cons a t ih =>
    rcases List.nodup_cons.mp hl with ⟨ha, ht⟩
    revert hmem
    refine Fin.cases ?_ ?_ i
    · intro hmem
      change (if h : a = a then (⟨0, Nat.zero_lt_succ t.length⟩ : Fin (a :: t).length) else _) = 0
      rw [dif_pos rfl]; rfl
    · intro j hmem
      change (if h : a = t[j] then (⟨0, Nat.zero_lt_succ t.length⟩ : Fin (a :: t).length) else (indexOfList t t[j] _).succ) = j.succ
      have hne : a ≠ t[j] := fun heq => ha (heq ▸ List.getElem_mem j.isLt)
      rw [dif_neg hne]
      exact congrArg Fin.succ (ih ht j _)

private abbrev cosetFinGSet {G : FinGroup} (H : Subgroup G) : FinGSet G where
  card := (canonRepsList H).length
  act g idx :=
    let r := G.toFin.symm (canonRepsList H)[idx]
    indexOfList (canonRepsList H) (cosetMinIdx H (G.mul g r)) (cosetMinIdx_mem_canonRepsList H _)
  act_one idx := by
    dsimp only
    rw [G.one_mul]
    have hmem := List.getElem_mem idx.isLt
    have hmin : cosetMinIdx H (G.toFin.symm (canonRepsList H)[idx]) = (canonRepsList H)[idx] :=
      (mem_canonRepsList H _).mp hmem
    have hidx : indexOfList (canonRepsList H) (cosetMinIdx H (G.toFin.symm (canonRepsList H)[idx]))
        (cosetMinIdx_mem_canonRepsList H _) =
        indexOfList (canonRepsList H) (canonRepsList H)[idx] hmem := by
      congr 1
    rw [hidx]
    exact indexOfList_get (canonRepsList H) (nodup_canonRepsList H) idx hmem
  act_mul g1 g2 idx := by
    dsimp only
    have hget := get_indexOfList (canonRepsList H) (cosetMinIdx H (G.mul g2 (G.toFin.symm (canonRepsList H)[idx])))
      (cosetMinIdx_mem_canonRepsList H _)
    have hsame : sameCoset H (G.mul g2 (G.toFin.symm (canonRepsList H)[idx]))
        (G.toFin.symm (canonRepsList H)[indexOfList (canonRepsList H)
          (cosetMinIdx H (G.mul g2 (G.toFin.symm (canonRepsList H)[idx])))
          (cosetMinIdx_mem_canonRepsList H _)]) = true := by
      rw [hget]
      exact (cosetMinIdx_spec H _).1
    have hsame2 := sameCoset_mul_left H g1 _ _ hsame
    have hmin := cosetMinIdx_eq_of_sameCoset H hsame2
    rw [← G.mul_assoc] at hmin
    congr 1

private def cosetBasepoint {G : FinGroup} (H : Subgroup G) : Fin (cosetFinGSet H).card :=
  indexOfList (canonRepsList H) (cosetMinIdx H G.one) (cosetMinIdx_mem_canonRepsList H G.one)

private theorem cosetBasepoint_act {G : FinGroup} (H : Subgroup G) (g : G.Carrier) :
    (canonRepsList H)[(cosetFinGSet H).act g (cosetBasepoint H)] = cosetMinIdx H g := by
  change (canonRepsList H)[indexOfList (canonRepsList H) _ _] = cosetMinIdx H g
  rw [get_indexOfList]
  have hget : (canonRepsList H)[cosetBasepoint H] = cosetMinIdx H G.one :=
    get_indexOfList (canonRepsList H) (cosetMinIdx H G.one) (cosetMinIdx_mem_canonRepsList H G.one)
  rw [hget]
  have h1 : sameCoset H G.one (G.toFin.symm (cosetMinIdx H G.one)) = true :=
    (cosetMinIdx_spec H G.one).1
  have h2 := sameCoset_mul_left H g _ _ h1
  rw [group_mul_one] at h2
  exact (cosetMinIdx_eq_of_sameCoset H h2).symm

private theorem canonRepsList_inj {G : FinGroup} (H : Subgroup G) {i j : Fin (canonRepsList H).length}
    (h : (canonRepsList H)[i] = (canonRepsList H)[j]) : i = j := by
  have hni := indexOfList_get (canonRepsList H) (nodup_canonRepsList H) i (List.getElem_mem i.isLt)
  have hnj := indexOfList_get (canonRepsList H) (nodup_canonRepsList H) j (List.getElem_mem j.isLt)
  have heq : indexOfList (canonRepsList H) (canonRepsList H)[i] (List.getElem_mem i.isLt) =
      indexOfList (canonRepsList H) (canonRepsList H)[j] (List.getElem_mem j.isLt) := by
    congr 1
  exact hni.symm.trans (heq.trans hnj)

private theorem coset_transitive {G : FinGroup} (H : Subgroup G) :
    ∀ x : Fin (cosetFinGSet H).card, ∃ g : G.Carrier, (cosetFinGSet H).act g (cosetBasepoint H) = x := by
  intro x
  refine ⟨G.toFin.symm (canonRepsList H)[x], ?_⟩
  have h1 := cosetBasepoint_act H (G.toFin.symm (canonRepsList H)[x])
  have h2 : cosetMinIdx H (G.toFin.symm (canonRepsList H)[x]) = (canonRepsList H)[x] :=
    (mem_canonRepsList H _).mp (List.getElem_mem x.isLt)
  rw [h2] at h1
  exact canonRepsList_inj H h1

private theorem coset_stabilizer {G : FinGroup} (H : Subgroup G) (g : G.Carrier) :
    (cosetFinGSet H).act g (cosetBasepoint H) = cosetBasepoint H ↔ H.mem g = true := by
  constructor
  · intro h
    have h1 : (canonRepsList H)[cosetBasepoint H] = cosetMinIdx H g :=
      (congrArg (fun idx => (canonRepsList H)[idx]) h.symm).trans (cosetBasepoint_act H g)
    have h2 : (canonRepsList H)[cosetBasepoint H] = cosetMinIdx H G.one :=
      get_indexOfList (canonRepsList H) (cosetMinIdx H G.one) (cosetMinIdx_mem_canonRepsList H G.one)
    have hsc := sameCoset_of_cosetMinIdx_eq H (h2.symm.trans h1)
    unfold sameCoset at hsc
    have hinv1 : G.inv G.one = G.one := by
      have := G.mul_left_inv G.one; rw [group_mul_one] at this; exact this
    rw [hinv1, G.one_mul] at hsc
    exact hsc
  · intro hg
    have hsc : sameCoset H G.one g = true := by
      unfold sameCoset
      have hinv1 : G.inv G.one = G.one := by
        have := G.mul_left_inv G.one; rw [group_mul_one] at this; exact this
      rw [hinv1, G.one_mul]
      exact hg
    have h1 := cosetBasepoint_act H g
    rw [← cosetMinIdx_eq_of_sameCoset H hsc] at h1
    have h2 : (canonRepsList H)[cosetBasepoint H] = cosetMinIdx H G.one :=
      get_indexOfList (canonRepsList H) (cosetMinIdx H G.one) (cosetMinIdx_mem_canonRepsList H G.one)
    exact canonRepsList_inj H (h1.trans h2.symm)

private theorem finSum_nat_bij {m n : Nat} (e : Fin m ≃ Fin n) (f : Fin n → Nat) :
    finSum 0 Nat.add (fun i => f (e i)) = finSum 0 Nat.add f := by
  have h1 : finSum 0 Nat.add (fun i : Fin m => f (e i)) =
      finSum 0 Nat.add (fun i : Fin m => finSum 0 Nat.add (fun j : Fin n => if j = e i then f j else 0)) :=
    finSum_nat_congr (fun i => by
      have h0 : finSum 0 Nat.add (fun j : Fin n => if j = e i then f j else 0) =
          finSum 0 Nat.add (fun j : Fin n => if j = e i then f (e i) else 0) :=
        finSum_nat_congr (fun j => by
          by_cases h : j = e i
          · subst h; simp only [↓reduceIte]
          · simp only [h, ↓reduceIte])
      rw [h0, finSum_nat_ite_eq])
  rw [h1, finSum_nat_swap]
  refine finSum_nat_congr (fun j => ?_)
  have h2 : finSum 0 Nat.add (fun i : Fin m => if j = e i then f j else 0) =
      finSum 0 Nat.add (fun i : Fin m => if i = e.symm j then f j else 0) :=
    finSum_nat_congr (fun i => by
      by_cases h : i = e.symm j
      · subst h; simp only [Equiv.apply_symm_apply, ↓reduceIte]
      · have hne : j ≠ e i := fun heq => h (by rw [heq, Equiv.symm_apply_apply])
        simp only [h, hne, ↓reduceIte])
  rw [h2]
  exact finSum_nat_ite_eq (e.symm j) (f j)

private theorem coset_lagrange {G : FinGroup} (H : Subgroup G) :
    (cosetFinGSet H).card * subgroupCard H = G.order := by
  let S := cosetFinGSet H
  have hcoset_size : ∀ idx : Fin S.card,
      finSum 0 Nat.add (fun k : Fin G.order =>
        if cosetMinIdx H (G.toFin.symm k) = (canonRepsList H)[idx] then 1 else 0) = subgroupCard H := by
    intro idx
    let r := G.toFin.symm (canonRepsList H)[idx]
    let e : Fin G.order ≃ Fin G.order :=
      { toFun := fun k => G.toFin (G.mul r (G.toFin.symm k))
        invFun := fun k => G.toFin (G.mul (G.inv r) (G.toFin.symm k))
        left_inv := fun k => by simp only [Equiv.symm_apply_apply, ← G.mul_assoc, G.mul_left_inv, G.one_mul, Equiv.apply_symm_apply]
        right_inv := fun k => by simp only [Equiv.symm_apply_apply, ← G.mul_assoc, group_mul_right_inv, G.one_mul, Equiv.apply_symm_apply] }
    rw [← finSum_nat_bij e]
    unfold subgroupCard
    refine finSum_nat_congr (fun k => ?_)
    have hiff : cosetMinIdx H (G.toFin.symm (e k)) = (canonRepsList H)[idx] ↔
        H.mem (G.toFin.symm k) = true := by
      have hek : G.toFin.symm (e k) = G.mul r (G.toFin.symm k) :=
        Equiv.symm_apply_apply G.toFin (G.mul r (G.toFin.symm k))
      rw [hek]
      have hrmin : cosetMinIdx H r = (canonRepsList H)[idx] :=
        (mem_canonRepsList H _).mp (List.getElem_mem idx.isLt)
      rw [← hrmin]
      constructor
      · intro h
        have hsc := sameCoset_of_cosetMinIdx_eq H h.symm
        unfold sameCoset at hsc
        rw [← G.mul_assoc, G.mul_left_inv, G.one_mul] at hsc
        exact hsc
      · intro hm
        apply cosetMinIdx_eq_of_sameCoset H
        have hsc : sameCoset H r (G.mul r (G.toFin.symm k)) = true := by
          unfold sameCoset
          rw [← G.mul_assoc, G.mul_left_inv, G.one_mul]
          exact hm
        exact sameCoset_symm H hsc
    by_cases h : H.mem (G.toFin.symm k) = true
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  have htotal : finSum 0 Nat.add (fun idx : Fin S.card =>
      finSum 0 Nat.add (fun k : Fin G.order =>
        if cosetMinIdx H (G.toFin.symm k) = (canonRepsList H)[idx] then 1 else 0)) =
      S.card * subgroupCard H := by
    rw [finSum_nat_congr hcoset_size, finSum_nat_const]
  rw [← htotal, finSum_nat_swap]
  have h1 : ∀ k : Fin G.order,
      finSum 0 Nat.add (fun idx : Fin S.card =>
        if cosetMinIdx H (G.toFin.symm k) = (canonRepsList H)[idx] then 1 else 0) = 1 := by
    intro k
    let idx0 : Fin S.card := indexOfList (canonRepsList H) (cosetMinIdx H (G.toFin.symm k))
      (cosetMinIdx_mem_canonRepsList H _)
    have h2 : finSum 0 Nat.add (fun idx : Fin S.card =>
        if cosetMinIdx H (G.toFin.symm k) = (canonRepsList H)[idx] then 1 else 0) =
        finSum 0 Nat.add (fun idx : Fin S.card => if idx = idx0 then 1 else 0) :=
      finSum_nat_congr (fun idx => by
        have hiff : cosetMinIdx H (G.toFin.symm k) = (canonRepsList H)[idx] ↔ idx = idx0 := by
          constructor
          · intro heq
            have hget : (canonRepsList H)[idx0] = cosetMinIdx H (G.toFin.symm k) :=
              get_indexOfList (canonRepsList H) _ _
            exact canonRepsList_inj H (heq.symm.trans hget.symm)
          · intro h; subst h; exact (get_indexOfList (canonRepsList H) _ _).symm
        by_cases h : idx = idx0
        · rw [if_pos (hiff.mpr h), if_pos h]
        · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h])
    rw [h2]
    exact finSum_nat_ite_eq idx0 1
  rw [finSum_nat_congr h1, finSum_nat_const, Nat.mul_one]

private theorem subgroup_to_interm {B : GaloisBase} (H : Subgroup B.G) :
    ∃ E : IntermSubalg B,
      (∀ x : B.Ω.Carrier, E.inImage x ↔ FixedBy H x) ∧
      (∀ g : B.G.Carrier, FixesSubalg E g ↔ H.mem g = true) ∧
      E.etale.dim * subgroupCard H = B.G.order := by
  let S := cosetFinGSet H
  rcases AObj_etale_and_eps (B := B) S with ⟨⟨E_et, hE_alg, hE_dim⟩, heps_bij⟩
  have hS_trans : IsTransitiveGSet S.toGSet :=
    ⟨⟨cosetBasepoint H⟩, fun x y => by
      rcases coset_transitive H x with ⟨gx, hgx⟩
      rcases coset_transitive H y with ⟨gy, hgy⟩
      refine ⟨B.G.mul gy (B.G.inv gx), ?_⟩
      change S.act (B.G.mul gy (B.G.inv gx)) x = y
      rw [← hgx]
      change S.act (B.G.mul gy (B.G.inv gx)) (S.act gx (cosetBasepoint H)) = y
      rw [← S.act_mul, B.G.mul_assoc, B.G.mul_left_inv, group_mul_one, hgy]⟩
  have hF_trans : IsTransitiveGSet (FObj B E_et.alg) := by
    rw [hE_alg]
    refine ⟨⟨(eps B S.toGSet).toFun (cosetBasepoint H)⟩, fun φ ψ => ?_⟩
    rcases heps_bij.2 φ with ⟨x, rfl⟩
    rcases heps_bij.2 ψ with ⟨y, rfl⟩
    rcases hS_trans.2 x y with ⟨g, hg⟩
    exact ⟨g, by rw [← (eps B S.toGSet).map_act, hg]⟩
  have hconn : IsConnectedFAlg E_et.alg := (connected_iff_transitive E_et).mpr hF_trans
  let emb : FAlgHom E_et.alg B.ΩAlg := hE_alg ▸ (eps B S.toGSet).toFun (cosetBasepoint H)
  let E : IntermSubalg B := ⟨E_et, hconn, emb⟩
  have hImg : ∀ x : B.Ω.Carrier, E.inImage x ↔ FixedBy H x := by
    intro x
    change (∃ a : E_et.alg.Carrier, emb.toFun a = x) ↔ FixedBy H x
    have hrew : (∃ a : E_et.alg.Carrier, emb.toFun a = x) ↔
        (∃ f : (AObj B S.toGSet).Carrier, f.toFun (cosetBasepoint H) = x) := by
      have hgen : ∀ (A : FAlg B.F) (hA : A = AObj B S.toGSet),
          (∃ a : A.Carrier, (hA ▸ (eps B S.toGSet).toFun (cosetBasepoint H) : FAlgHom A B.ΩAlg).toFun a = x) ↔
          (∃ f : (AObj B S.toGSet).Carrier, f.toFun (cosetBasepoint H) = x) := by
        intro A hA; subst hA; exact Iff.rfl
      exact hgen E_et.alg hE_alg
    rw [hrew]
    constructor
    · rintro ⟨f, rfl⟩ h hh
      have hf : f.toFun (S.act h (cosetBasepoint H)) = B.act h (f.toFun (cosetBasepoint H)) :=
        GSetHom.map_act f h (cosetBasepoint H)
      rw [← hf]
      rw [(coset_stabilizer H h).mpr hh]
    · intro hfix
      let rep : Fin S.card → B.G.Carrier := fun idx => B.G.toFin.symm (canonRepsList H)[idx]
      have hrep_act : ∀ idx, S.act (rep idx) (cosetBasepoint H) = idx := by
        intro idx
        have h1 := cosetBasepoint_act H (rep idx)
        have h2 : cosetMinIdx H (rep idx) = (canonRepsList H)[idx] :=
          (mem_canonRepsList H _).mp (List.getElem_mem idx.isLt)
        rw [h2] at h1
        exact canonRepsList_inj H h1
      let f : (AObj B S.toGSet).Carrier :=
        { toFun := fun idx => B.act (rep idx) x
          map_act := fun g idx => by
            change B.act (rep (S.act g idx)) x = B.act g (B.act (rep idx) x)
            rw [← B.act_mul]
            have hsame : S.act (B.G.mul (B.G.inv (rep (S.act g idx))) (B.G.mul g (rep idx))) (cosetBasepoint H) =
                cosetBasepoint H := by
              have hstep : S.act g (S.act (rep idx) (cosetBasepoint H)) =
                  S.act (rep (S.act g idx)) (cosetBasepoint H) := by
                rw [hrep_act idx, hrep_act (S.act g idx)]
              rw [S.act_mul, S.act_mul, hstep, ← S.act_mul, B.G.mul_left_inv, S.act_one]
            have hmem : H.mem (B.G.mul (B.G.inv (rep (S.act g idx))) (B.G.mul g (rep idx))) = true :=
              (coset_stabilizer H _).mp hsame
            have hfx := hfix _ hmem
            have h2 := congrArg (B.act (rep (S.act g idx))) hfx
            rw [← B.act_mul, ← B.G.mul_assoc, group_mul_right_inv, B.G.one_mul] at h2
            exact h2.symm }
      refine ⟨f, ?_⟩
      change B.act (rep (cosetBasepoint H)) x = x
      exact hfix _ ((coset_stabilizer H _).mp (hrep_act (cosetBasepoint H)))
  have hFix : ∀ g : B.G.Carrier, FixesSubalg E g ↔ H.mem g = true := by
    intro g
    change (∀ a : E_et.alg.Carrier, B.act g (emb.toFun a) = emb.toFun a) ↔ H.mem g = true
    have hrew : (∀ a : E_et.alg.Carrier, B.act g (emb.toFun a) = emb.toFun a) ↔
        (FObj B (AObj B S.toGSet)).act g ((eps B S.toGSet).toFun (cosetBasepoint H)) =
          (eps B S.toGSet).toFun (cosetBasepoint H) := by
      have hgen : ∀ (A : FAlg B.F) (hA : A = AObj B S.toGSet),
          (∀ a : A.Carrier, B.act g ((hA ▸ (eps B S.toGSet).toFun (cosetBasepoint H) : FAlgHom A B.ΩAlg).toFun a) =
            (hA ▸ (eps B S.toGSet).toFun (cosetBasepoint H) : FAlgHom A B.ΩAlg).toFun a) ↔
          (FObj B (AObj B S.toGSet)).act g ((eps B S.toGSet).toFun (cosetBasepoint H)) =
            (eps B S.toGSet).toFun (cosetBasepoint H) := by
        intro A hA; subst hA
        constructor
        · intro h; exact falgHom_ext h
        · intro h a; exact congrArg (fun φ => φ.toFun a) h
      exact hgen E_et.alg hE_alg
    rw [hrew, ← (eps B S.toGSet).map_act]
    constructor
    · intro h; exact (coset_stabilizer H g).mp (heps_bij.1 h)
    · intro h
      change (eps B S.toGSet).toFun (S.act g (cosetBasepoint H)) = (eps B S.toGSet).toFun (cosetBasepoint H)
      rw [(coset_stabilizer H g).mpr h]
  refine ⟨E, hImg, hFix, ?_⟩
  change E_et.dim * subgroupCard H = B.G.order
  rw [hE_dim]
  exact coset_lagrange H

private theorem interm_to_subgroup {B : GaloisBase} (E : IntermSubalg B) :
    ∃ H : Subgroup B.G,
      (∀ g : B.G.Carrier, H.mem g = true ↔ FixesSubalg E g) ∧
      (∀ x : B.Ω.Carrier, FixedBy H x ↔ E.inImage x) ∧
      E.etale.dim * subgroupCard H = B.G.order ∧
      (IsGStable E ↔ IsNormalSubgroup H) := by
  have hpts_bij := etale_pts_bijective E.etale
  let emb0 : (FObj B E.etale.alg).Carrier := E.emb
  let idxOf : (FObj B E.etale.alg).Carrier → Fin E.etale.dim :=
    fun φ => Classical.choose (hpts_bij.2 φ)
  have hidxOf : ∀ φ, E.etale.pts (idxOf φ) = φ :=
    fun φ => Classical.choose_spec (hpts_bij.2 φ)
  let H : Subgroup B.G :=
    { mem := fun g => decide (idxOf ((FObj B E.etale.alg).act g emb0) = idxOf emb0)
      mem_one := by
        simp only [(FObj B E.etale.alg).act_one, decide_eq_true_eq]
      mem_mul := fun a b ha hb => by
        simp only [decide_eq_true_eq] at ha hb ⊢
        have ha' : (FObj B E.etale.alg).act a emb0 = emb0 := by
          rw [← hidxOf ((FObj B E.etale.alg).act a emb0), ha, hidxOf]
        have hb' : (FObj B E.etale.alg).act b emb0 = emb0 := by
          rw [← hidxOf ((FObj B E.etale.alg).act b emb0), hb, hidxOf]
        rw [(FObj B E.etale.alg).act_mul, hb', ha']
      mem_inv := fun a ha => by
        simp only [decide_eq_true_eq] at ha ⊢
        have ha' : (FObj B E.etale.alg).act a emb0 = emb0 := by
          rw [← hidxOf ((FObj B E.etale.alg).act a emb0), ha, hidxOf]
        have hi : (FObj B E.etale.alg).act (B.G.inv a) emb0 = emb0 := by
          conv => lhs; rw [← ha']
          rw [← (FObj B E.etale.alg).act_mul, B.G.mul_left_inv, (FObj B E.etale.alg).act_one]
        rw [hi] }
  have hH_iff : ∀ g : B.G.Carrier, H.mem g = true ↔ FixesSubalg E g := by
    intro g
    simp only [H, decide_eq_true_eq]
    constructor
    · intro h a
      have h' : (FObj B E.etale.alg).act g emb0 = emb0 := by
        rw [← hidxOf ((FObj B E.etale.alg).act g emb0), h, hidxOf]
      exact congrArg (fun φ => φ.toFun a) h'
    · intro h
      have h' : (FObj B E.etale.alg).act g emb0 = emb0 := falgHom_ext h
      rw [h']
  have htrans : IsTransitiveGSet (FObj B E.etale.alg) :=
    (connected_iff_transitive E.etale).mp E.conn
  let S := cosetFinGSet H
  let rep : Fin S.card → B.G.Carrier := fun idx => B.G.toFin.symm (canonRepsList H)[idx]
  have hrep_act : ∀ idx, S.act (rep idx) (cosetBasepoint H) = idx := by
    intro idx
    have h1 := cosetBasepoint_act H (rep idx)
    have h2 : cosetMinIdx H (rep idx) = (canonRepsList H)[idx] :=
      (mem_canonRepsList H _).mp (List.getElem_mem idx.isLt)
    rw [h2] at h1
    exact canonRepsList_inj H h1
  -- Orbit-stabilizer G-set isomorphism `u : S -> F(E)`
  let u : GSetHom S.toGSet (FObj B E.etale.alg) :=
    { toFun := fun idx => (FObj B E.etale.alg).act (rep idx) emb0
      map_act := fun g idx => by
        change (FObj B E.etale.alg).act (rep (S.act g idx)) emb0 =
          (FObj B E.etale.alg).act g ((FObj B E.etale.alg).act (rep idx) emb0)
        rw [← (FObj B E.etale.alg).act_mul]
        have hsame : S.act (B.G.mul (B.G.inv (rep (S.act g idx))) (B.G.mul g (rep idx))) (cosetBasepoint H) =
            cosetBasepoint H := by
          have hstep : S.act g (S.act (rep idx) (cosetBasepoint H)) =
              S.act (rep (S.act g idx)) (cosetBasepoint H) := by
            rw [hrep_act idx, hrep_act (S.act g idx)]
          rw [S.act_mul, S.act_mul, hstep, ← S.act_mul, B.G.mul_left_inv, S.act_one]
        have hfix : FixesSubalg E (B.G.mul (B.G.inv (rep (S.act g idx))) (B.G.mul g (rep idx))) :=
          (hH_iff _).mp ((coset_stabilizer H _).mp hsame)
        have hact : (FObj B E.etale.alg).act (B.G.mul (B.G.inv (rep (S.act g idx))) (B.G.mul g (rep idx))) emb0 = emb0 :=
          falgHom_ext hfix
        have h2 := congrArg ((FObj B E.etale.alg).act (rep (S.act g idx))) hact
        rw [← (FObj B E.etale.alg).act_mul, ← B.G.mul_assoc, group_mul_right_inv, B.G.one_mul] at h2
        exact h2.symm }
  have hu_bij : Function.Bijective u.toFun := by
    constructor
    · intro i1 i2 h
      have hact : (FObj B E.etale.alg).act (B.G.mul (B.G.inv (rep i1)) (rep i2)) emb0 = emb0 := by
        rw [(FObj B E.etale.alg).act_mul]
        change (FObj B E.etale.alg).act (B.G.inv (rep i1)) (u.toFun i2) = emb0
        rw [← h]
        change (FObj B E.etale.alg).act (B.G.inv (rep i1)) ((FObj B E.etale.alg).act (rep i1) emb0) = emb0
        rw [← (FObj B E.etale.alg).act_mul, B.G.mul_left_inv, (FObj B E.etale.alg).act_one]
      have hmem : H.mem (B.G.mul (B.G.inv (rep i1)) (rep i2)) = true :=
        (hH_iff _).mpr (fun a => congrArg (fun φ => φ.toFun a) hact)
      have hstab := (coset_stabilizer H _).mpr hmem
      have h2 := congrArg (S.act (rep i1)) hstab
      rw [← S.act_mul, ← B.G.mul_assoc, group_mul_right_inv, B.G.one_mul, hrep_act i2, hrep_act i1] at h2
      exact h2.symm
    · intro φ
      rcases htrans.2 emb0 φ with ⟨g, hg⟩
      refine ⟨S.act g (cosetBasepoint H), ?_⟩
      change (FObj B E.etale.alg).act (rep (S.act g (cosetBasepoint H))) emb0 = φ
      rw [← hg]
      have hsame : S.act (B.G.mul (B.G.inv g) (rep (S.act g (cosetBasepoint H)))) (cosetBasepoint H) =
          cosetBasepoint H := by
        rw [S.act_mul, hrep_act, ← S.act_mul, B.G.mul_left_inv, S.act_one]
      have hfix := (hH_iff _).mp ((coset_stabilizer H _).mp hsame)
      have hact : (FObj B E.etale.alg).act (B.G.mul (B.G.inv g) (rep (S.act g (cosetBasepoint H)))) emb0 = emb0 :=
        falgHom_ext hfix
      have h2 := congrArg ((FObj B E.etale.alg).act g) hact
      rw [← (FObj B E.etale.alg).act_mul, ← B.G.mul_assoc, group_mul_right_inv, B.G.one_mul] at h2
      exact h2
  -- Deduce `FixedBy H x ↔ E.inImage x` directly via `eta_bijective E.etale` and `u`!
  have hFix_iff : ∀ x : B.Ω.Carrier, FixedBy H x ↔ E.inImage x := by
    intro x
    constructor
    · intro hfix
      -- Build `f : AObj (FObj E)` from `x` via `u^{-1}`: `f(u(idx)) = act (rep idx) x`
      let uInv : (FObj B E.etale.alg).Carrier → Fin S.card := fun φ => Classical.choose (hu_bij.2 φ)
      have huInv : ∀ φ, u.toFun (uInv φ) = φ := fun φ => Classical.choose_spec (hu_bij.2 φ)
      have huInv_u : ∀ idx, uInv (u.toFun idx) = idx := fun idx => hu_bij.1 (huInv (u.toFun idx))
      let f : (AObj B (FObj B E.etale.alg)).Carrier :=
        { toFun := fun φ => B.act (rep (uInv φ)) x
          map_act := fun g φ => by
            have hact_u : u.toFun (S.act g (uInv φ)) = (FObj B E.etale.alg).act g φ := by
              rw [u.map_act, huInv]
            have heq_idx : uInv ((FObj B E.etale.alg).act g φ) = S.act g (uInv φ) := by
              rw [← hact_u, huInv_u]
            rw [heq_idx]
            change B.act (rep (S.act g (uInv φ))) x = B.act g (B.act (rep (uInv φ)) x)
            rw [← B.act_mul]
            have hsame : S.act (B.G.mul (B.G.inv (rep (S.act g (uInv φ)))) (B.G.mul g (rep (uInv φ)))) (cosetBasepoint H) =
                cosetBasepoint H := by
              have hstep : S.act g (S.act (rep (uInv φ)) (cosetBasepoint H)) =
                  S.act (rep (S.act g (uInv φ))) (cosetBasepoint H) := by
                rw [hrep_act (uInv φ), hrep_act (S.act g (uInv φ))]
              rw [S.act_mul, S.act_mul, hstep, ← S.act_mul, B.G.mul_left_inv, S.act_one]
            have hfx := hfix _ ((coset_stabilizer H _).mp hsame)
            have h2 := congrArg (B.act (rep (S.act g (uInv φ)))) hfx
            rw [← B.act_mul, ← B.G.mul_assoc, group_mul_right_inv, B.G.one_mul] at h2
            exact h2.symm }
      rcases (eta_bijective E.etale).2 f with ⟨a, ha⟩
      refine ⟨a, ?_⟩
      have h0 : E.emb.toFun a = f.toFun E.emb := congrArg (fun k => k.toFun E.emb) ha
      rw [h0]
      change B.act (rep (uInv E.emb)) x = x
      have hu0 : u.toFun (cosetBasepoint H) = E.emb := by
        change (FObj B E.etale.alg).act (rep (cosetBasepoint H)) E.emb = E.emb
        exact falgHom_ext ((hH_iff _).mp ((coset_stabilizer H _).mp (hrep_act (cosetBasepoint H))))
      have hidx0 : uInv E.emb = cosetBasepoint H := by rw [← hu0, huInv_u]
      rw [hidx0]
      exact hfix _ ((coset_stabilizer H _).mp (hrep_act (cosetBasepoint H)))
    · rintro ⟨a, rfl⟩ h hh
      exact (hH_iff h).mp hh a
  -- Deduce `E.etale.dim = S.card` from `Fin S.card ≃ FObj E ≃ Fin E.etale.dim`
  have hdim_eq : E.etale.dim = S.card := by
    let eSF : Fin S.card ≃ Fin E.etale.dim :=
      { toFun := fun idx => idxOf (u.toFun idx)
        invFun := fun j => Classical.choose (hu_bij.2 (E.etale.pts j))
        left_inv := fun idx => hu_bij.1 (by
          rw [Classical.choose_spec (hu_bij.2 (E.etale.pts (idxOf (u.toFun idx)))), hidxOf])
        right_inv := fun j => hpts_bij.1 (by
          rw [hidxOf, Classical.choose_spec (hu_bij.2 (E.etale.pts j))]) }
    have h1 := finSum_nat_bij eSF (fun _ => 1)
    rw [finSum_nat_const, finSum_nat_const, Nat.mul_one, Nat.mul_one] at h1
    exact h1.symm
  -- Normality: `IsGStable E ↔ IsNormalSubgroup H`
  have hnorm : IsGStable E ↔ IsNormalSubgroup H := by
    constructor
    · intro hstab g h hh
      rw [hH_iff]
      intro a
      rcases hstab (B.G.inv g) (E.emb.toFun a) ⟨a, rfl⟩ with ⟨a', ha'⟩
      have hfix_a' : B.act h (E.emb.toFun a') = E.emb.toFun a' := (hH_iff h).mp hh a'
      rw [B.act_mul, B.act_mul, ← ha', hfix_a', ha', ← B.act_mul, group_mul_right_inv, B.act_one]
    · intro hnorm g x hx
      rw [← hFix_iff]
      intro h hh
      have hconj : H.mem (B.G.mul (B.G.mul (B.G.inv g) h) g) = true := by
        have hc := hnorm (B.G.inv g) h hh
        rw [group_inv_inv] at hc
        exact hc
      have hfx : B.act (B.G.mul (B.G.mul (B.G.inv g) h) g) x = x := (hFix_iff x).mpr hx _ hconj
      have h2 := congrArg (B.act g) hfx
      rw [← B.act_mul, ← B.G.mul_assoc, ← B.G.mul_assoc, group_mul_right_inv, B.G.one_mul, B.act_mul] at h2
      exact h2
  exact ⟨H, hH_iff, hFix_iff, hdim_eq ▸ coset_lagrange H, hnorm⟩

/-! ## Section 4: Coupled Positive (`F_4 / F_2`, `G = C_2`) and Negative (`F_2[eps]/(eps^2)`) Witnesses -/

private abbrev F2Field : FieldData where
  Carrier := Bool
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  inv := id
  zero_ne_one := Bool.noConfusion
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  add_left_neg := by intro a; cases a <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_inv_cancel := by intro a h; cases a; exact absurd rfl h; rfl

private abbrev f4Mul (x y : Bool × Bool) : Bool × Bool :=
  (xor (and x.1 y.1) (and x.2 y.2), xor (xor (and x.1 y.2) (and x.2 y.1)) (and x.2 y.2))

private abbrev f4Inv : Bool × Bool → Bool × Bool
  | (false, false) => (false, false)
  | (true, false) => (true, false)
  | (false, true) => (true, true)
  | (true, true) => (false, true)

private abbrev F4Field : FieldData where
  Carrier := Bool × Bool
  zero := (false, false)
  one := (true, false)
  add x y := (xor x.1 y.1, xor x.2 y.2)
  neg := id
  mul := f4Mul
  inv := f4Inv
  zero_ne_one := by intro h; exact Bool.noConfusion (congrArg Prod.fst h)
  add_assoc := by intro ⟨a1,a2⟩ ⟨b1,b2⟩ ⟨c1,c2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  zero_add := by intro ⟨a1,a2⟩; cases a1 <;> cases a2 <;> rfl
  add_comm := by intro ⟨a1,a2⟩ ⟨b1,b2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  add_left_neg := by intro ⟨a1,a2⟩; cases a1 <;> cases a2 <;> rfl
  mul_assoc := by intro ⟨a1,a2⟩ ⟨b1,b2⟩ ⟨c1,c2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  one_mul := by intro ⟨a1,a2⟩; cases a1 <;> cases a2 <;> rfl
  mul_comm := by intro ⟨a1,a2⟩ ⟨b1,b2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  left_distrib := by intro ⟨a1,a2⟩ ⟨b1,b2⟩ ⟨c1,c2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  mul_inv_cancel := by intro ⟨a1,a2⟩ h; cases a1 <;> cases a2; exact absurd rfl h; all_goals rfl

private abbrev C2Group : FinGroup where
  Carrier := Bool
  order := 2
  toFin :=
    { toFun := fun b => if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
      invFun := fun i => decide (i.val = 1)
      left_inv := by intro b; cases b <;> rfl
      right_inv := by intro ⟨v, hv⟩; cases v with | zero => rfl | succ v' => cases v' with | zero => rfl | succ _ => omega }
  one := false
  mul := xor
  inv := id
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_left_inv := by intro a; cases a <;> rfl

private abbrev f4Frob (g : Bool) (x : Bool × Bool) : Bool × Bool :=
  if g then (xor x.1 x.2, x.2) else x

private theorem f4_descent (S : FinGSet C2Group) :
    ∃ (basis : Fin S.card → (Fin S.card → F4Field.Carrier))
      (invMat : Fin S.card → Fin S.card → F4Field.Carrier),
      (∀ j g i, basis j (S.act g i) = f4Frob g (basis j i)) ∧
      (∀ i i', finSum F4Field.zero F4Field.add (fun j => F4Field.mul (basis j i) (invMat j i')) =
        if i = i' then F4Field.one else F4Field.zero) ∧
      (∀ j j', finSum F4Field.zero F4Field.add (fun i => F4Field.mul (invMat j i) (basis j' i)) =
        if j = j' then F4Field.one else F4Field.zero) := by
  let σ : Fin S.card → Fin S.card := S.act true
  have hσ_invol : ∀ i, σ (σ i) = i := fun i => by
    change S.act true (S.act true i) = i
    rw [← S.act_mul]; exact S.act_one i
  -- Self-inverse equivariant basis over F4:
  -- if σ j = j: δ_j
  -- if σ j ≠ j: at j take α = (false, true), at σ j take α+1 = (true, true), else 0
  let basis : Fin S.card → Fin S.card → Bool × Bool := fun j i =>
    if σ j = j then (if i = j then (true, false) else (false, false))
    else if i = j then (false, true)
    else if i = σ j then (true, true)
    else (false, false)
  have hsymm : ∀ j i, basis j i = basis i j := by
    intro j i
    by_cases hj : σ j = j
    · by_cases hi : σ i = i
      · simp only [basis, hj, hi, ↓reduceIte]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]
        · have hji : j ≠ i := fun h => hij h.symm
          simp only [hij, hji, ↓reduceIte]
      · simp only [basis, hj, hi, ↓reduceIte]
        have hne1 : i ≠ j := fun h => hi (h ▸ hj)
        have hne2 : j ≠ i := fun h => hne1 h.symm
        have hne3 : j ≠ σ i := fun h => by
          have := congrArg σ h; rw [hj, hσ_invol] at this; exact hne2 this
        simp only [hne1, hne2, hne3, ↓reduceIte]
    · by_cases hi : σ i = i
      · simp only [basis, hj, hi, ↓reduceIte]
        have hne1 : i ≠ j := fun h => hj (h ▸ hi)
        have hne2 : j ≠ i := fun h => hne1 h.symm
        have hne3 : i ≠ σ j := fun h => by
          have := congrArg σ h; rw [hi, hσ_invol] at this; exact hne1 this
        simp only [hne1, hne2, hne3, ↓reduceIte]
      · simp only [basis, hj, hi, ↓reduceIte]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]
        · have hji : j ≠ i := fun h => hij h.symm
          by_cases his : i = σ j
          · have hjs : j = σ i := by rw [his, hσ_invol]
            rw [if_neg hij, if_pos his, if_neg hji, if_pos hjs]
          · have hjs : j ≠ σ i := fun h => his (by rw [h, hσ_invol])
            rw [if_neg hij, if_neg his, if_neg hji, if_neg hjs]
  have hact : ∀ j g i, basis j (S.act g i) = f4Frob g (basis j i) := by
    intro j g i
    cases g with
    | false => rw [S.act_one]; rfl
    | true =>
      change basis j (σ i) = f4Frob true (basis j i)
      by_cases hj : σ j = j
      · simp only [basis, hj, ↓reduceIte]
        by_cases hij : i = j
        · subst hij; rw [hj]; simp only [↓reduceIte]; rfl
        · have hne : σ i ≠ j := fun h => hij (by have := congrArg σ h; rw [hσ_invol, hj] at this; exact this)
          simp only [hij, hne, ↓reduceIte]; rfl
      · simp only [basis, hj, ↓reduceIte]
        by_cases hij : i = j
        · subst hij; simp only [hj, ↓reduceIte]; rfl
        · by_cases his : i = σ j
          · have hsi : σ i = j := by rw [his, hσ_invol]
            rw [if_pos hsi, if_neg hij, if_pos his]; rfl
          · have hne1 : σ i ≠ j := fun h => his (by rw [← h, hσ_invol])
            have hne2 : σ i ≠ σ j := fun h => hij (by have := congrArg σ h; rw [hσ_invol, hσ_invol] at this; exact this)
            rw [if_neg hne1, if_neg hne2, if_neg hij, if_neg his]; rfl
  have horth : ∀ i i' : Fin S.card,
      finSum F4Field.zero F4Field.add (fun j => F4Field.mul (basis j i) (basis j i')) =
        if i = i' then F4Field.one else F4Field.zero := by
    intro i i'
    by_cases hi : σ i = i
    · have hsum : finSum F4Field.zero F4Field.add (fun j => F4Field.mul (basis j i) (basis j i')) =
          finSum F4Field.zero F4Field.add (fun j => if j = i then F4Field.mul (basis j i) (basis j i') else F4Field.zero) :=
        finSum_congr (fun j => by
          by_cases hji : j = i
          · rw [if_pos hji]
          · rw [if_neg hji, hsymm j i]
            dsimp only [basis]
            rw [if_pos hi, if_neg hji]
            exact field_zero_mul F4Field _)
      rw [hsum, finSum_ite_eq_field F4Field i]
      dsimp only [basis]
      rw [if_pos hi, if_pos rfl]
      by_cases hii' : i = i'
      · subst hii'; rw [if_pos hi, if_pos rfl]; rfl
      · have hi'i : i' ≠ i := fun h => hii' h.symm
        rw [if_pos hi, if_neg hi'i, if_neg hii']; rfl
    · -- Only `j = i` and `j = σ i` contribute!
      have hne_i : i ≠ σ i := fun h => hi h.symm
      have hterm : ∀ j : Fin S.card,
          F4Field.mul (basis j i) (basis j i') =
            F4Field.add
              (if j = i then F4Field.mul (basis i i) (basis i i') else F4Field.zero)
              (if j = σ i then F4Field.mul (basis (σ i) i) (basis (σ i) i') else F4Field.zero) := by
        intro j
        by_cases hji : j = i
        · rw [hji, if_pos rfl, if_neg hne_i, field_add_zero]
        · by_cases hjs : j = σ i
          · rw [hjs, if_neg hi, if_pos rfl, F4Field.zero_add]
          · rw [if_neg hji, if_neg hjs, F4Field.zero_add, hsymm j i]
            dsimp only [basis]
            rw [if_neg hi, if_neg hji, if_neg hjs]
            exact field_zero_mul F4Field _
      rw [finSum_congr hterm, finSum_add_field, finSum_ite_eq_field F4Field i, finSum_ite_eq_field F4Field (σ i)]
      have hne_si : σ (σ i) ≠ σ i := by rw [hσ_invol]; exact hne_i
      have hbi_i : basis i i = (false, true) := by
        dsimp only [basis]; rw [if_neg hi, if_pos rfl]
      have hbsi_i : basis (σ i) i = (true, true) := by
        dsimp only [basis]; rw [if_neg hne_si, if_neg hne_i, hσ_invol, if_pos rfl]
      rw [hbi_i, hbsi_i]
      by_cases hii' : i = i'
      · subst hii'
        rw [hbi_i, hbsi_i, if_pos rfl]; rfl
      · by_cases hi's : i' = σ i
        · subst hi's
          have hbi_s : basis i (σ i) = (true, true) := by
            dsimp only [basis]; rw [if_neg hi, if_neg hi, if_pos rfl]
          have hbsi_s : basis (σ i) (σ i) = (false, true) := by
            dsimp only [basis]; rw [if_neg hne_si, if_pos rfl]
          rw [hbi_s, hbsi_s, if_neg hne_i]; rfl
        · have hne1 : i' ≠ i := fun h => hii' h.symm
          have hbi_i' : basis i i' = (false, false) := by
            dsimp only [basis]; rw [if_neg hi, if_neg hne1, if_neg hi's]
          have hbsi_i' : basis (σ i) i' = (false, false) := by
            dsimp only [basis]; rw [if_neg hne_si, if_neg hi's, hσ_invol, if_neg hne1]
          rw [hbi_i', hbsi_i', if_neg hii']; rfl
  refine ⟨basis, basis, hact, horth, fun j j' => ?_⟩
  rw [finSum_congr (fun i => by rw [hsymm j i, hsymm j' i])]
  exact horth j j'

private abbrev F4OverF2 : GaloisBase where
  F := F2Field
  Ω := F4Field
  G := C2Group
  incl b := (b, false)
  incl_zero := rfl
  incl_one := rfl
  incl_add := by intro a b; cases a <;> cases b <;> rfl
  incl_mul := by intro a b; cases a <;> cases b <;> rfl
  act := f4Frob
  act_one := fun _ => rfl
  act_mul := by intro g h ⟨a,b⟩; cases g <;> cases h <;> cases a <;> cases b <;> rfl
  act_add := by intro g ⟨a1,a2⟩ ⟨b1,b2⟩; cases g <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  act_mul_ring := by intro g ⟨a1,a2⟩ ⟨b1,b2⟩; cases g <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  act_incl := by intro g c; cases g <;> cases c <;> rfl
  fixed_eq_F := by
    intro ⟨a, b⟩
    constructor
    · intro h
      have h1 := h true
      cases a <;> cases b
      · exact ⟨false, rfl⟩
      · exact absurd (congrArg Prod.fst h1) Bool.noConfusion
      · exact ⟨true, rfl⟩
      · exact absurd (congrArg Prod.fst h1) Bool.noConfusion
    · rintro ⟨c, hc⟩ g
      rw [← hc]
      cases g <;> cases c <;> rfl
  descent := f4_descent

private def trivialSubgroupC2 : Subgroup C2Group where
  mem b := !b
  mem_one := rfl
  mem_mul := by intro a b ha hb; cases a <;> cases b <;> simp_all
  mem_inv := by intro a ha; exact ha

private theorem F4OverF2_has_dim2_interm :
    ∃ E : IntermSubalg F4OverF2, E.etale.dim = 2 := by
  rcases subgroup_to_interm (B := F4OverF2) trivialSubgroupC2 with ⟨E, _, _, hdeg⟩
  have hcard : subgroupCard trivialSubgroupC2 = 1 := rfl
  rw [hcard, Nat.mul_one] at hdeg
  exact ⟨E, hdeg⟩

/-- Negative witness: dual numbers `F_2[eps]/(eps^2)` over `F_2`. -/
private abbrev dualF2Alg : FAlg F2Field where
  Carrier := Bool × Bool
  zero := (false, false)
  one := (true, false)
  add x y := (xor x.1 y.1, xor x.2 y.2)
  neg := id
  mul x y := (and x.1 y.1, xor (and x.1 y.2) (and x.2 y.1))
  smul c x := (and c x.1, and c x.2)
  add_assoc := by intro ⟨a1,a2⟩ ⟨b1,b2⟩ ⟨c1,c2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  zero_add := by intro ⟨a1,a2⟩; cases a1 <;> cases a2 <;> rfl
  add_comm := by intro ⟨a1,a2⟩ ⟨b1,b2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  add_left_neg := by intro ⟨a1,a2⟩; cases a1 <;> cases a2 <;> rfl
  mul_assoc := by intro ⟨a1,a2⟩ ⟨b1,b2⟩ ⟨c1,c2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  one_mul := by intro ⟨a1,a2⟩; cases a1 <;> cases a2 <;> rfl
  mul_comm := by intro ⟨a1,a2⟩ ⟨b1,b2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  left_distrib := by intro ⟨a1,a2⟩ ⟨b1,b2⟩ ⟨c1,c2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  one_smul := by intro ⟨a1,a2⟩; cases a1 <;> cases a2 <;> rfl
  mul_smul := by intro c d ⟨a1,a2⟩; cases c <;> cases d <;> cases a1 <;> cases a2 <;> rfl
  smul_add := by intro c ⟨a1,a2⟩ ⟨b1,b2⟩; cases c <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  add_smul := by intro c d ⟨a1,a2⟩; cases c <;> cases d <;> cases a1 <;> cases a2 <;> rfl
  smul_mul_assoc := by intro c ⟨a1,a2⟩ ⟨b1,b2⟩; cases c <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

private def dualAugHom : FAlgHom dualF2Alg F4OverF2.ΩAlg where
  toFun x := (x.1, false)
  map_one := rfl
  map_add := by intro ⟨a1,a2⟩ ⟨b1,b2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  map_mul := by intro ⟨a1,a2⟩ ⟨b1,b2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  map_smul := by intro c ⟨a1,a2⟩; cases c <;> cases a1 <;> cases a2 <;> rfl

private theorem dualF2Alg_negative_witness :
    (∃ a : dualF2Alg.Carrier, a ≠ dualF2Alg.zero ∧ dualF2Alg.mul a a = dualF2Alg.zero) ∧
    (∃ φ0 : FAlgHom dualF2Alg F4OverF2.ΩAlg, ∀ φ : FAlgHom dualF2Alg F4OverF2.ΩAlg, φ = φ0) ∧
    ¬ Function.Injective (eta F4OverF2 dualF2Alg).toFun := by
  have hnil : ∃ a : dualF2Alg.Carrier, a ≠ dualF2Alg.zero ∧ dualF2Alg.mul a a = dualF2Alg.zero :=
    ⟨(false, true), by intro h; exact Bool.noConfusion (congrArg Prod.snd h), rfl⟩
  have huniq : ∀ φ : FAlgHom dualF2Alg F4OverF2.ΩAlg, φ = dualAugHom := by
    intro φ
    have h0 : φ.toFun (false, false) = (false, false) := falgHom_map_zero φ
    have h1 : φ.toFun (true, false) = (true, false) := φ.map_one
    have heps : φ.toFun (false, true) = (false, false) := by
      have hsq : F4OverF2.ΩAlg.mul (φ.toFun (false, true)) (φ.toFun (false, true)) = (false, false) := by
        rw [← φ.map_mul]; exact h0
      cases hval : φ.toFun (false, true) with
      | mk u v =>
        rw [hval] at hsq
        cases u <;> cases v
        · rfl
        · exact absurd (congrArg Prod.fst hsq) Bool.noConfusion
        · exact absurd (congrArg Prod.fst hsq) Bool.noConfusion
        · exact absurd (congrArg Prod.snd hsq) Bool.noConfusion
    apply falgHom_ext
    intro ⟨a, b⟩
    cases a <;> cases b
    · exact h0
    · exact heps
    · exact h1
    · have h11 : (true, true) = dualF2Alg.add (true, false) (false, true) := rfl
      rw [h11, φ.map_add, h1, heps]; rfl
  have hnot_inj : ¬ Function.Injective (eta F4OverF2 dualF2Alg).toFun := by
    intro hinj
    have heq : (eta F4OverF2 dualF2Alg).toFun (false, true) =
        (eta F4OverF2 dualF2Alg).toFun (false, false) := by
      apply gsetHom_ext
      intro φ
      rw [huniq φ]; rfl
    exact Bool.noConfusion (congrArg Prod.snd (hinj heq))
  exact ⟨hnil, ⟨dualAugHom, huniq⟩, hnot_inj⟩

end OMA.S_mo_481032.Proof

theorem OMA.solution : type_of% @OMA.S_mo_481032.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro B
    refine ⟨fun A => ⟨OMA.S_mo_481032.Proof.etale_pts_bijective A,
                      OMA.S_mo_481032.Proof.eta_bijective A⟩,
            fun S => OMA.S_mo_481032.Proof.AObj_etale_and_eps S,
            fun _ _ _ _ => rfl,
            fun _ _ _ _ => rfl⟩
  · intro B
    exact ⟨fun A => OMA.S_mo_481032.Proof.connected_iff_transitive A,
           fun E => OMA.S_mo_481032.Proof.interm_to_subgroup E,
           fun H => OMA.S_mo_481032.Proof.subgroup_to_interm H⟩
  · exact ⟨OMA.S_mo_481032.Proof.F4OverF2, rfl,
           OMA.S_mo_481032.Proof.F4OverF2_has_dim2_interm,
           OMA.S_mo_481032.Proof.dualF2Alg,
           OMA.S_mo_481032.Proof.dualF2Alg_negative_witness⟩
