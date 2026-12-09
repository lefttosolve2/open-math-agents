import OMAStatements.S_mo_289045

/-!
Complete proof for MO #289045:
1. Basic field, field-extension, and finite-sum identities;
2. `[K ⊗_k A, K ⊗_k A] = K ⊗_k [A, A]` via basis expansion;
3. Finite-dimensional linear algebra (`KSpace`, `InSpan`, `LinIndep`, `HasCoord`,
   Steinitz dimension bound `linIndep_length_le`, maximal basis, double annihilator);
4. Coordinate-functional descent from a nonzero right ideal `S ⊆ K ⊗_k [A, A]` to a
   principal nonzero right ideal `I ⊆ [A, A]` and minimal right ideal `L ⊆ I ⊆ [A, A]`.
-/

namespace OMA.S_mo_289045

section FieldBasic
variable {k K : Type}

private theorem add_zero (F : FieldLike k) (a : k) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]
private theorem add_right_neg (F : FieldLike k) (a : k) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]
private theorem mul_one (F : FieldLike k) (a : k) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]
private theorem right_distrib (F : FieldLike k) (a b c : k) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]
private theorem add_left_cancel (F : FieldLike k) {a b c : k} (h : F.add a b = F.add a c) : b = c := by
  rw [← F.zero_add b, ← F.add_left_neg a, F.add_assoc, h, ← F.add_assoc, F.add_left_neg, F.zero_add]
private theorem mul_zero (F : FieldLike k) (a : k) : F.mul a F.zero = F.zero :=
  add_left_cancel F (a := F.mul a F.zero) (by rw [← F.left_distrib, F.zero_add, add_zero])
private theorem zero_mul (F : FieldLike k) (a : k) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, mul_zero]
private theorem neg_eq_of_add_eq_zero (F : FieldLike k) {a b : k} (h : F.add a b = F.zero) : b = F.neg a :=
  add_left_cancel F (by rw [h, add_right_neg])
private theorem neg_zero (F : FieldLike k) : F.neg F.zero = F.zero :=
  (neg_eq_of_add_eq_zero F (F.zero_add F.zero)).symm
private theorem add_add_comm (F : FieldLike k) (a b c d : k) :
    F.add (F.add a b) (F.add c d) = F.add (F.add a c) (F.add b d) := by
  rw [F.add_assoc, ← F.add_assoc b c d, F.add_comm b c, F.add_assoc c b d, ← F.add_assoc]
private theorem neg_add (F : FieldLike k) (a b : k) : F.neg (F.add a b) = F.add (F.neg a) (F.neg b) :=
  (neg_eq_of_add_eq_zero F (by rw [add_add_comm, add_right_neg, add_right_neg, F.zero_add])).symm
private theorem mul_neg (F : FieldLike k) (a b : k) : F.mul a (F.neg b) = F.neg (F.mul a b) :=
  neg_eq_of_add_eq_zero F (by rw [← F.left_distrib, add_right_neg, mul_zero])
private theorem neg_mul (F : FieldLike k) (a b : k) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, mul_neg, F.mul_comm]
private theorem inv_mul_cancel (F : FieldLike k) {a : k} (h : a ≠ F.zero) : F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel a h]
private theorem ext_map_neg {Fk : FieldLike k} {FK : FieldLike K} (E : FieldExt Fk FK) (a : k) :
    E.ι (Fk.neg a) = FK.neg (E.ι a) :=
  neg_eq_of_add_eq_zero FK (by rw [← E.map_add, add_right_neg, E.map_zero])

private theorem finSum_congr (F : FieldLike k) {m : Nat} {f g : Fin m → k} (h : ∀ i, f i = g i) :
    finSum F f = finSum F g := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg₂ F.add (ih (fun i => h i.castSucc)) (h (Fin.last m))

private theorem finSum_zero (F : FieldLike k) {m : Nat} : finSum F (fun _ : Fin m => F.zero) = F.zero := by
  induction m with
  | zero => rfl
  | succ _ ih => exact (congrArg (F.add · F.zero) ih).trans (F.zero_add F.zero)

private theorem finSum_add (F : FieldLike k) {m : Nat} (f g : Fin m → k) :
    finSum F (fun i => F.add (f i) (g i)) = F.add (finSum F f) (finSum F g) := by
  induction m with
  | zero => exact (F.zero_add F.zero).symm
  | succ m ih =>
    change F.add (finSum F _) (F.add (f _) (g _)) = F.add (F.add (finSum F _) (f _)) (F.add (finSum F _) (g _))
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc), add_add_comm]

private theorem finSum_neg (F : FieldLike k) {m : Nat} (f : Fin m → k) :
    finSum F (fun i => F.neg (f i)) = F.neg (finSum F f) := by
  induction m with
  | zero => exact (neg_zero F).symm
  | succ m ih =>
    change F.add (finSum F _) (F.neg (f _)) = F.neg (F.add (finSum F _) (f _))
    rw [ih (fun i => f i.castSucc), neg_add]

private theorem finSum_mul_left (F : FieldLike k) {m : Nat} (c : k) (f : Fin m → k) :
    F.mul c (finSum F f) = finSum F (fun i => F.mul c (f i)) := by
  induction m with
  | zero => exact mul_zero F c
  | succ m ih =>
    change F.mul c (F.add (finSum F _) (f _)) = F.add (finSum F _) (F.mul c (f _))
    rw [F.left_distrib, ih (fun i => f i.castSucc)]

private theorem finSum_mul_right (F : FieldLike k) {m : Nat} (f : Fin m → k) (c : k) :
    F.mul (finSum F f) c = finSum F (fun i => F.mul (f i) c) := by
  rw [F.mul_comm, finSum_mul_left]; exact finSum_congr F (fun i => F.mul_comm c (f i))

private theorem finSum_comm (F : FieldLike k) {m p : Nat} (f : Fin m → Fin p → k) :
    finSum F (fun i => finSum F (fun j => f i j)) = finSum F (fun j => finSum F (fun i => f i j)) := by
  induction m with
  | zero => exact (finSum_zero F).symm
  | succ m ih =>
    change F.add (finSum F _) (finSum F _) = finSum F (fun j => F.add (finSum F _) (f _ j))
    rw [ih (fun i => f i.castSucc), finSum_add]

private theorem ext_map_finSum {Fk : FieldLike k} {FK : FieldLike K}
    (E : FieldExt Fk FK) {m : Nat} (f : Fin m → k) :
    E.ι (finSum Fk f) = finSum FK (fun i => E.ι (f i)) := by
  induction m with
  | zero => exact E.map_zero
  | succ m ih =>
    change E.ι (Fk.add (finSum Fk _) (f _)) = FK.add (finSum FK _) (E.ι (f _))
    rw [E.map_add, ih (fun i => f i.castSucc)]

private theorem finSum_ite_eq (F : FieldLike k) {m : Nat} (j : Fin m) (a : k) :
    finSum F (fun i => if i = j then a else F.zero) = a := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    refine Fin.lastCases ?_ ?_ j
    · change F.add (finSum F (fun i : Fin m => if i.castSucc = Fin.last m then a else F.zero))
        (if Fin.last m = Fin.last m then a else F.zero) = a
      rw [finSum_congr F (g := fun _ => F.zero) (fun i =>
        if_neg (fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h))), finSum_zero, if_pos rfl, F.zero_add]
    · intro j₀
      change F.add (finSum F (fun i : Fin m => if i.castSucc = j₀.castSucc then a else F.zero))
        (if Fin.last m = j₀.castSucc then a else F.zero) = a
      rw [finSum_congr F (g := fun i => if i = j₀ then a else F.zero) (fun i => by
        by_cases h : i = j₀
        · subst h; rw [if_pos rfl, if_pos rfl]
        · rw [if_neg (show i.castSucc ≠ j₀.castSucc from fun hc => h (Fin.ext (congrArg (fun x : Fin (m + 1) => x.val) hc))), if_neg h]),
        ih j₀, if_neg (fun h => Nat.ne_of_lt j₀.isLt (congrArg Fin.val h).symm), add_zero]

private def basisVec (F : FieldLike k) {n : Nat} (i : Fin n) : Fin n → k :=
  fun l => if l = i then F.one else F.zero

private theorem scMul_basisVec (F : FieldLike k) {n : Nat}
    (sc : Fin n → Fin n → Fin n → k) (i j l : Fin n) :
    scMul F sc (basisVec F i) (basisVec F j) l = sc i j l := by
  change finSum F (fun i' => finSum F (fun j' =>
    F.mul (F.mul (if i' = i then F.one else F.zero) (if j' = j then F.one else F.zero)) (sc i' j' l))) = _
  rw [finSum_congr F (g := fun i' => if i' = i then sc i j l else F.zero) (fun i' => by
    by_cases hi : i' = i
    · subst hi
      rw [if_pos rfl, if_pos rfl, finSum_congr F (g := fun j' => if j' = j then sc i' j l else F.zero) (fun j' => by
        by_cases hj : j' = j
        · subst hj; rw [if_pos rfl, if_pos rfl, F.one_mul, F.one_mul]
        · rw [if_neg hj, if_neg hj, mul_zero, zero_mul]), finSum_ite_eq]
    · rw [if_neg hi, if_neg hi, finSum_congr F (g := fun _ => F.zero) (fun _ => by
        rw [zero_mul, zero_mul]), finSum_zero]), finSum_ite_eq]
end FieldBasic

section Part1
variable {k K : Type} {Fk : FieldLike k} {FK : FieldLike K}

private theorem inTensor_smul (E : FieldExt Fk FK) {n : Nat} {W : (Fin n → k) → Prop}
    (c : K) {x : Fin n → K} (hx : InTensorSubspace E W x) : InTensorSubspace E W (vSmul FK c x) := by
  induction hx with
  | zero =>
    have h : vSmul FK c (vZero FK (n := n)) = vZero FK := funext (fun _ : Fin n => mul_zero FK c)
    rw [h]; exact .zero
  | pure d hw =>
    rename_i w
    have h : vSmul FK c (vSmul FK d (fun i => E.ι (w i))) = vSmul FK (FK.mul c d) (fun i => E.ι (w i)) :=
      funext (fun _ => (FK.mul_assoc _ _ _).symm)
    rw [h]; exact .pure (FK.mul c d) hw
  | @add x₁ x₂ _ _ ih1 ih2 =>
    have h : vSmul FK c (vAdd FK x₁ x₂) = vAdd FK (vSmul FK c x₁) (vSmul FK c x₂) :=
      funext (fun _ => FK.left_distrib _ _ _)
    rw [h]; exact .add ih1 ih2

private theorem inTensor_vFinSum (E : FieldExt Fk FK) {n m : Nat} {W : (Fin n → k) → Prop}
    (f : Fin m → Fin n → K) (hf : ∀ i, InTensorSubspace E W (f i)) :
    InTensorSubspace E W (fun l => finSum FK (fun i => f i l)) := by
  induction m with
  | zero => exact .zero
  | succ m ih => exact .add (ih (fun i => f i.castSucc) (fun i => hf i.castSucc)) (hf (Fin.last m))

private theorem extComm_to_tensor (E : FieldExt Fk FK) {n : Nat} (A : FinDimAlg Fk n)
    {x : Fin n → K} (hx : InExtCommSubspace E A x) : InTensorSubspace E (InCommSubspace A) x := by
  induction hx with
  | zero => exact .zero
  | add _ _ ih1 ih2 => exact .add ih1 ih2
  | smul c _ ih => exact inTensor_smul E c ih
  | comm u v =>
    have hcomm : vAdd FK (extMul E A u v) (vNeg FK (extMul E A v u)) =
        fun l => finSum FK (fun i => finSum FK (fun j =>
          vSmul FK (FK.mul (u i) (v j)) (fun l' => E.ι (vAdd Fk
            (scMul Fk A.sc (basisVec Fk i) (basisVec Fk j))
            (vNeg Fk (scMul Fk A.sc (basisVec Fk j) (basisVec Fk i))) l')) l)) := by
      funext l
      change FK.add (finSum FK (fun i => finSum FK (fun j => FK.mul (FK.mul (u i) (v j)) (E.ι (A.sc i j l)))))
        (FK.neg (finSum FK (fun i => finSum FK (fun j => FK.mul (FK.mul (v i) (u j)) (E.ι (A.sc i j l)))))) = _
      rw [finSum_comm FK (fun i j => FK.mul (FK.mul (v i) (u j)) (E.ι (A.sc i j l))), ← finSum_neg, ← finSum_add]
      refine finSum_congr FK (fun i => ?_)
      rw [← finSum_neg, ← finSum_add]
      refine finSum_congr FK (fun j => ?_)
      change _ = FK.mul (FK.mul (u i) (v j)) (E.ι (Fk.add
        (scMul Fk A.sc (basisVec Fk i) (basisVec Fk j) l)
        (Fk.neg (scMul Fk A.sc (basisVec Fk j) (basisVec Fk i) l))))
      rw [scMul_basisVec, scMul_basisVec, E.map_add, ext_map_neg, FK.left_distrib, mul_neg, FK.mul_comm (v j) (u i)]
    rw [hcomm]
    exact inTensor_vFinSum E _ (fun i => inTensor_vFinSum E _ (fun j =>
      .pure (FK.mul (u i) (v j)) (InCommSubspace.comm (basisVec Fk i) (basisVec Fk j))))

private theorem map_comm_to_extComm (E : FieldExt Fk FK) {n : Nat} (A : FinDimAlg Fk n)
    {w : Fin n → k} (hw : InCommSubspace A w) : InExtCommSubspace E A (fun l => E.ι (w l)) := by
  induction hw with
  | zero =>
    have h : (fun _ : Fin n => E.ι Fk.zero) = vZero FK := funext (fun _ => E.map_zero)
    change InExtCommSubspace E A (fun _ : Fin n => E.ι Fk.zero)
    rw [h]; exact .zero
  | @add u₁ u₂ _ _ ih1 ih2 =>
    have h : (fun l => E.ι (vAdd Fk u₁ u₂ l)) = vAdd FK (fun l => E.ι (u₁ l)) (fun l => E.ι (u₂ l)) :=
      funext (fun l => E.map_add _ _)
    rw [h]; exact .add ih1 ih2
  | @smul c u₁ _ ih =>
    have h : (fun l => E.ι (vSmul Fk c u₁ l)) = vSmul FK (E.ι c) (fun l => E.ι (u₁ l)) :=
      funext (fun l => E.map_mul _ _)
    rw [h]; exact .smul (E.ι c) ih
  | comm u v =>
    have h : (fun l => E.ι (vAdd Fk (scMul Fk A.sc u v) (vNeg Fk (scMul Fk A.sc v u)) l)) =
        vAdd FK (extMul E A (fun i => E.ι (u i)) (fun i => E.ι (v i)))
          (vNeg FK (extMul E A (fun i => E.ι (v i)) (fun i => E.ι (u i)))) := by
      funext l
      change E.ι (Fk.add (scMul Fk A.sc u v l) (Fk.neg (scMul Fk A.sc v u l))) = _
      rw [E.map_add, ext_map_neg]
      have hsc : ∀ a b : Fin n → k, E.ι (scMul Fk A.sc a b l) =
          extMul E A (fun i => E.ι (a i)) (fun i => E.ι (b i)) l := fun a b => by
        change E.ι (finSum Fk (fun i => finSum Fk (fun j => Fk.mul (Fk.mul (a i) (b j)) (A.sc i j l)))) = _
        rw [ext_map_finSum]
        refine finSum_congr FK (fun i => ?_)
        rw [ext_map_finSum]
        exact finSum_congr FK (fun j => by rw [E.map_mul, E.map_mul])
      rw [hsc u v, hsc v u]; rfl
    rw [h]; exact .comm _ _

private theorem tensor_to_extComm (E : FieldExt Fk FK) {n : Nat} (A : FinDimAlg Fk n)
    {x : Fin n → K} (hx : InTensorSubspace E (InCommSubspace A) x) : InExtCommSubspace E A x := by
  induction hx with
  | zero => exact .zero
  | pure c hw => exact .smul c (map_comm_to_extComm E A hw)
  | add _ _ ih1 ih2 => exact .add ih1 ih2
end Part1

section LinAlg
variable {k V : Type} {F : FieldLike k}

private structure KSpace (F : FieldLike k) (V : Type) where
  vzero : V
  vadd : V → V → V
  vneg : V → V
  vsmul : k → V → V
  add_assoc : ∀ x y z, vadd (vadd x y) z = vadd x (vadd y z)
  add_comm : ∀ x y, vadd x y = vadd y x
  zero_add : ∀ x, vadd vzero x = x
  add_left_neg : ∀ x, vadd (vneg x) x = vzero
  smul_add : ∀ c x y, vsmul c (vadd x y) = vadd (vsmul c x) (vsmul c y)
  add_smul : ∀ a b x, vsmul (F.add a b) x = vadd (vsmul a x) (vsmul b x)
  mul_smul : ∀ a b x, vsmul (F.mul a b) x = vsmul a (vsmul b x)
  one_smul : ∀ x, vsmul F.one x = x

private theorem ks_add_zero (S : KSpace F V) (x : V) : S.vadd x S.vzero = x := by
  rw [S.add_comm, S.zero_add]
private theorem ks_add_right_neg (S : KSpace F V) (x : V) : S.vadd x (S.vneg x) = S.vzero := by
  rw [S.add_comm, S.add_left_neg]
private theorem ks_add_left_cancel (S : KSpace F V) {a b c : V} (h : S.vadd a b = S.vadd a c) : b = c := by
  rw [← S.zero_add b, ← S.add_left_neg a, S.add_assoc, h, ← S.add_assoc, S.add_left_neg, S.zero_add]
private theorem ks_add_add_comm (S : KSpace F V) (a b c d : V) :
    S.vadd (S.vadd a b) (S.vadd c d) = S.vadd (S.vadd a c) (S.vadd b d) := by
  rw [S.add_assoc, ← S.add_assoc b c d, S.add_comm b c, S.add_assoc c b d, ← S.add_assoc]
private theorem ks_zero_smul (S : KSpace F V) (x : V) : S.vsmul F.zero x = S.vzero :=
  ks_add_left_cancel S (a := S.vsmul F.zero x) (by rw [← S.add_smul, F.zero_add, ks_add_zero])
private theorem ks_smul_zero (S : KSpace F V) (c : k) : S.vsmul c S.vzero = S.vzero :=
  ks_add_left_cancel S (a := S.vsmul c S.vzero) (by rw [← S.smul_add, S.zero_add, ks_add_zero])
private theorem ks_neg_one_smul (S : KSpace F V) (x : V) : S.vsmul (F.neg F.one) x = S.vneg x := by
  apply ks_add_left_cancel S (a := x)
  calc S.vadd x (S.vsmul (F.neg F.one) x)
      = S.vadd (S.vsmul F.one x) (S.vsmul (F.neg F.one) x) := by rw [S.one_smul]
    _ = S.vsmul (F.add F.one (F.neg F.one)) x := (S.add_smul _ _ _).symm
    _ = S.vadd x (S.vneg x) := by rw [add_right_neg, ks_zero_smul, ks_add_right_neg]

private def vecSpace (F : FieldLike k) (n : Nat) : KSpace F (Fin n → k) where
  vzero := vZero F; vadd := vAdd F; vneg := vNeg F; vsmul := vSmul F
  add_assoc _ _ _ := funext (fun _ => F.add_assoc _ _ _)
  add_comm _ _ := funext (fun _ => F.add_comm _ _)
  zero_add _ := funext (fun _ => F.zero_add _)
  add_left_neg _ := funext (fun _ => F.add_left_neg _)
  smul_add _ _ _ := funext (fun _ => F.left_distrib _ _ _)
  add_smul _ _ _ := funext (fun _ => right_distrib F _ _ _)
  mul_smul _ _ _ := funext (fun _ => F.mul_assoc _ _ _)
  one_smul _ := funext (fun _ => F.one_mul _)

private def extSpace {K : Type} {FK : FieldLike K} (E : FieldExt F FK) : KSpace F K where
  vzero := FK.zero; vadd := FK.add; vneg := FK.neg; vsmul c x := FK.mul (E.ι c) x
  add_assoc := FK.add_assoc; add_comm := FK.add_comm; zero_add := FK.zero_add
  add_left_neg := FK.add_left_neg; smul_add c x y := FK.left_distrib (E.ι c) x y
  add_smul a b x := by rw [E.map_add, right_distrib]
  mul_smul a b x := by rw [E.map_mul, FK.mul_assoc]
  one_smul x := by rw [E.map_one, FK.one_mul]

private inductive InSpan (S : KSpace F V) : List V → V → Prop where
  | nil : InSpan S [] S.vzero
  | cons {v : V} {vs : List V} (c : k) {y : V} :
      InSpan S vs y → InSpan S (v :: vs) (S.vadd (S.vsmul c v) y)

private theorem inSpan_zero (S : KSpace F V) (vs : List V) : InSpan S vs S.vzero := by
  induction vs with
  | nil => exact .nil
  | cons v _ ih => have h := InSpan.cons (v := v) F.zero ih; rw [ks_zero_smul, S.zero_add] at h; exact h

private theorem inSpan_add (S : KSpace F V) {vs : List V} {x y : V}
    (hx : InSpan S vs x) (hy : InSpan S vs y) : InSpan S vs (S.vadd x y) := by
  induction hx generalizing y with
  | nil => cases hy; rw [S.zero_add]; exact .nil
  | cons c₁ _ ih => cases hy with | cons c₂ hy' => rw [ks_add_add_comm, ← S.add_smul]; exact .cons (F.add c₁ c₂) (ih hy')

private theorem inSpan_smul (S : KSpace F V) {vs : List V} (a : k) {x : V}
    (hx : InSpan S vs x) : InSpan S vs (S.vsmul a x) := by
  induction hx with
  | nil => rw [ks_smul_zero]; exact .nil
  | cons c _ ih => rw [S.smul_add, ← S.mul_smul]; exact .cons (F.mul a c) ih

private theorem inSpan_neg (S : KSpace F V) {vs : List V} {x : V} (hx : InSpan S vs x) :
    InSpan S vs (S.vneg x) := by rw [← ks_neg_one_smul S x]; exact inSpan_smul S (F.neg F.one) hx
private theorem inSpan_tail (S : KSpace F V) {v : V} {vs : List V} {x : V} (hx : InSpan S vs x) :
    InSpan S (v :: vs) x := by rw [← S.zero_add x, ← ks_zero_smul S v]; exact .cons F.zero hx
private theorem inSpan_head (S : KSpace F V) (v : V) (vs : List V) : InSpan S (v :: vs) v := by
  have h := InSpan.cons (v := v) F.one (inSpan_zero S vs); rw [S.one_smul, ks_add_zero] at h; exact h
private theorem inSpan_mem (S : KSpace F V) {vs : List V} {x : V} (hx : x ∈ vs) : InSpan S vs x := by
  induction hx with | head => exact inSpan_head S _ _ | tail _ _ ih => exact inSpan_tail S ih

private theorem inSpan_subset (S : KSpace F V) {vs ws : List V}
    (h : ∀ v ∈ vs, InSpan S ws v) {x : V} (hx : InSpan S vs x) : InSpan S ws x := by
  induction hx with
  | nil => exact inSpan_zero S ws
  | cons c _ ih => exact inSpan_add S (inSpan_smul S c (h _ (List.Mem.head _))) (ih (fun u hu => h u (List.Mem.tail _ hu)))

private theorem inSpan_subspace (S : KSpace F V) {P : V → Prop} (h0 : P S.vzero)
    (hadd : ∀ x y, P x → P y → P (S.vadd x y)) (hsmul : ∀ c x, P x → P (S.vsmul c x))
    {vs : List V} (hvs : ∀ v ∈ vs, P v) {x : V} (hx : InSpan S vs x) : P x := by
  induction hx with
  | nil => exact h0
  | cons c _ ih => exact hadd _ _ (hsmul c _ (hvs _ (List.Mem.head _))) (ih (fun u hu => hvs u (List.Mem.tail _ hu)))

private def LinIndep (S : KSpace F V) : List V → Prop
  | [] => True
  | v :: vs => ¬ InSpan S vs v ∧ LinIndep S vs

private theorem decomp_unique (S : KSpace F V) {v : V} {vs : List V} (hnot : ¬ InSpan S vs v)
    {c₁ c₂ : k} {y₁ y₂ : V} (hy₁ : InSpan S vs y₁) (hy₂ : InSpan S vs y₂)
    (heq : S.vadd (S.vsmul c₁ v) y₁ = S.vadd (S.vsmul c₂ v) y₂) : c₁ = c₂ ∧ y₁ = y₂ := by
  have hc : c₁ = c₂ := Classical.byContradiction fun hne => by
    have hd : F.add c₁ (F.neg c₂) ≠ F.zero := fun h0 => hne (by
      rw [← add_zero F c₁, ← F.add_left_neg c₂, ← F.add_assoc, h0, F.zero_add])
    have hdiff : S.vsmul (F.add c₁ (F.neg c₂)) v = S.vadd y₂ (S.vneg y₁) := by
      apply ks_add_left_cancel S (a := S.vadd (S.vsmul c₂ v) y₁)
      have hL : S.vadd (S.vadd (S.vsmul c₂ v) y₁) (S.vsmul (F.add c₁ (F.neg c₂)) v) = S.vadd (S.vsmul c₁ v) y₁ := by
        rw [S.add_smul, S.add_comm (S.vsmul c₁ v), ks_add_add_comm, ← S.add_smul, add_right_neg, ks_zero_smul, S.zero_add, S.add_comm]
      have hR : S.vadd (S.vadd (S.vsmul c₂ v) y₁) (S.vadd y₂ (S.vneg y₁)) = S.vadd (S.vsmul c₂ v) y₂ := by
        rw [ks_add_add_comm, ks_add_right_neg, ks_add_zero]
      rw [hL, hR, heq]
    have h1 := inSpan_smul S (F.inv (F.add c₁ (F.neg c₂))) (hdiff ▸ inSpan_add S hy₂ (inSpan_neg S hy₁))
    rw [← S.mul_smul, inv_mul_cancel F hd, S.one_smul] at h1
    exact hnot h1
  subst hc; exact ⟨rfl, ks_add_left_cancel S heq⟩

private inductive HasCoord (S : KSpace F V) : List V → Nat → V → k → Prop where
  | zero {v : V} {vs : List V} (c : k) {y : V} : InSpan S vs y → HasCoord S (v :: vs) 0 (S.vadd (S.vsmul c v) y) c
  | succ {v : V} {vs : List V} {j : Nat} (c : k) {y : V} {d : k} :
      HasCoord S vs j y d → HasCoord S (v :: vs) (j + 1) (S.vadd (S.vsmul c v) y) d

private theorem hasCoord_inSpan (S : KSpace F V) {bs : List V} {j : Nat} {x : V} {c : k}
    (h : HasCoord S bs j x c) : InSpan S bs x := by
  induction h with | zero c hy => exact .cons c hy | succ c _ ih => exact .cons c ih

private theorem hasCoord_exists (S : KSpace F V) {bs : List V} {j : Nat} {x : V}
    (hj : j < bs.length) (hx : InSpan S bs x) : ∃ c, HasCoord S bs j x c := by
  induction j generalizing bs x with
  | zero => cases hx with | nil => cases hj | cons c hy => exact ⟨c, .zero c hy⟩
  | succ j ih =>
    cases hx with | nil => cases hj | cons c hy =>
      obtain ⟨d, hd⟩ := ih (Nat.lt_of_succ_lt_succ hj) hy; exact ⟨d, .succ c hd⟩

private theorem hasCoord_unique (S : KSpace F V) {bs : List V} {j : Nat} {x : V} {c₁ c₂ : k}
    (hli : LinIndep S bs) (h1 : HasCoord S bs j x c₁) (h2 : HasCoord S bs j x c₂) : c₁ = c₂ := by
  induction h1 generalizing c₂ with
  | zero c₁ hy₁ =>
    generalize hx : S.vadd (S.vsmul c₁ _) _ = x' at h2
    cases h2 with | zero c₂ hy₂ => exact (decomp_unique S hli.1 hy₁ hy₂ hx).1
  | succ c₁ h1' ih =>
    generalize hx : S.vadd (S.vsmul c₁ _) _ = x' at h2
    cases h2 with | succ c₂ h2' =>
      have hy := (decomp_unique S hli.1 (hasCoord_inSpan S h1') (hasCoord_inSpan S h2') hx).2
      subst hy; exact ih hli.2 h2'

private theorem hasCoord_zero (S : KSpace F V) {bs : List V} {j : Nat} (hj : j < bs.length) :
    HasCoord S bs j S.vzero F.zero := by
  induction j generalizing bs with
  | zero => cases bs with | nil => cases hj | cons v vs => have h := HasCoord.zero (v := v) F.zero (inSpan_zero S vs); rw [ks_zero_smul, S.zero_add] at h; exact h
  | succ j ih => cases bs with | nil => cases hj | cons v _ => have h := HasCoord.succ (v := v) F.zero (ih (Nat.lt_of_succ_lt_succ hj)); rw [ks_zero_smul, S.zero_add] at h; exact h

private theorem hasCoord_add (S : KSpace F V) {bs : List V} {j : Nat} {x₁ x₂ : V} {c₁ c₂ : k}
    (h1 : HasCoord S bs j x₁ c₁) (h2 : HasCoord S bs j x₂ c₂) : HasCoord S bs j (S.vadd x₁ x₂) (F.add c₁ c₂) := by
  induction h1 generalizing x₂ c₂ with
  | zero c₁ hy₁ => cases h2 with | zero c₂ hy₂ => rw [ks_add_add_comm, ← S.add_smul]; exact .zero (F.add c₁ c₂) (inSpan_add S hy₁ hy₂)
  | succ c₁ _ ih => cases h2 with | succ c₂ h2' => rw [ks_add_add_comm, ← S.add_smul]; exact .succ (F.add c₁ c₂) (ih h2')

private theorem hasCoord_smul (S : KSpace F V) {bs : List V} {j : Nat} (a : k) {x : V} {c : k}
    (h : HasCoord S bs j x c) : HasCoord S bs j (S.vsmul a x) (F.mul a c) := by
  induction h with
  | zero c hy => rw [S.smul_add, ← S.mul_smul]; exact .zero (F.mul a c) (inSpan_smul S a hy)
  | succ c _ ih => rw [S.smul_add, ← S.mul_smul]; exact .succ (F.mul a c) ih

private theorem hasCoord_append_self (S : KSpace F V) (pre : List V) (b : V) (post : List V) :
    HasCoord S (pre ++ b :: post) pre.length b F.one := by
  induction pre with
  | nil =>
    have h : HasCoord S (b :: post) 0 (S.vadd (S.vsmul F.one b) S.vzero) F.one := .zero F.one (inSpan_zero S post)
    rw [S.one_smul, ks_add_zero] at h; exact h
  | cons v _ ih =>
    have h := HasCoord.succ (v := v) F.zero ih
    rw [ks_zero_smul, S.zero_add] at h; exact h

private theorem hasCoord_append_post (S : KSpace F V) (pre : List V) (b : V) (post : List V)
    {y : V} (hy : InSpan S post y) : HasCoord S (pre ++ b :: post) pre.length y F.zero := by
  induction pre with
  | nil => rw [← S.zero_add y, ← ks_zero_smul S b]; exact .zero F.zero hy
  | cons v _ ih => rw [← S.zero_add y, ← ks_zero_smul S v]; exact .succ F.zero ih

private theorem extend_basis (S : KSpace F V) (xs : List V) :
    ∀ acc : List V, LinIndep S acc →
      ∃ pre : List V, LinIndep S (pre ++ acc) ∧ ∀ x ∈ xs, InSpan S (pre ++ acc) x := by
  induction xs with
  | nil => intro acc hacc; exact ⟨[], hacc, fun _ h => nomatch h⟩
  | cons x _ ih =>
    intro acc hacc
    obtain ⟨pre, hli, hcov⟩ := ih acc hacc
    cases Classical.em (InSpan S (pre ++ acc) x) with
    | inl hx => exact ⟨pre, hli, fun y hy => by cases hy with | head => exact hx | tail _ hy' => exact hcov y hy'⟩
    | inr hx => exact ⟨x :: pre, ⟨hx, hli⟩, fun y hy => by cases hy with | head => exact inSpan_head S x _ | tail _ hy' => exact inSpan_tail S (hcov y hy')⟩

private def finList {α : Type} : {m : Nat} → (Fin m → α) → List α
  | 0, _ => []
  | _ + 1, f => f (Fin.last _) :: finList (fun i => f i.castSucc)

private theorem mem_finList {α : Type} {m : Nat} (f : Fin m → α) (i : Fin m) : f i ∈ finList f := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ _ ih => exact Fin.lastCases (List.Mem.head _) (fun i₀ => List.Mem.tail _ (ih (fun j => f j.castSucc) i₀)) i

private theorem split_last_nonzero {n : Nat} (vs : List (Fin (n + 1) → k)) :
    (∀ v ∈ vs, v (Fin.last n) = F.zero) ∨
    ∃ pre w post, vs = pre ++ w :: post ∧ w (Fin.last n) ≠ F.zero ∧ ∀ u ∈ post, u (Fin.last n) = F.zero := by
  induction vs with
  | nil => exact Or.inl (fun _ h => nomatch h)
  | cons v vs ih =>
    cases ih with
    | inr h => obtain ⟨pre, w, post, hvs, hw, hpost⟩ := h; exact Or.inr ⟨v :: pre, w, post, congrArg (v :: ·) hvs, hw, hpost⟩
    | inl hall =>
      cases Classical.em (v (Fin.last n) = F.zero) with
      | inl hv => exact Or.inl (fun u hu => by cases hu with | head => exact hv | tail _ hu' => exact hall u hu')
      | inr hv => exact Or.inr ⟨[], v, vs, rfl, hv, hall⟩

private theorem inSpan_proj_lift {n : Nat} {us : List (Fin (n + 1) → k)}
    (h0 : ∀ u ∈ us, u (Fin.last n) = F.zero) {z : Fin (n + 1) → k} (hz0 : z (Fin.last n) = F.zero)
    (hsp : InSpan (vecSpace F n) (us.map (fun u i => u i.castSucc)) (fun i => z i.castSucc)) :
    InSpan (vecSpace F (n + 1)) us z := by
  induction us generalizing z with
  | nil =>
    generalize hzeq : (fun i : Fin n => z i.castSucc) = z0 at hsp
    cases hsp with | nil =>
      have hz : z = vZero F := funext (Fin.lastCases hz0 (fun i => congrFun hzeq i))
      rw [hz]; exact .nil
  | cons u us ih =>
    generalize hzeq : (fun i : Fin n => z i.castSucc) = z0 at hsp
    cases hsp with | cons c hy =>
      rename_i y'
      let z' : Fin (n + 1) → k := vAdd F z (vNeg F (vSmul F c u))
      have hz'0 : z' (Fin.last n) = F.zero := by
        change F.add (z (Fin.last n)) (F.neg (F.mul c (u (Fin.last n)))) = F.zero
        rw [hz0, h0 u (List.Mem.head _), mul_zero, neg_zero, F.zero_add]
      have hyeq : (fun i : Fin n => z' i.castSucc) = y' := funext (fun i => by
        have hi := congrFun hzeq i
        change F.add (z i.castSucc) (F.neg (F.mul c (u i.castSucc))) = y' i
        rw [hi]; change F.add (F.add (F.mul c (u i.castSucc)) (y' i)) (F.neg (F.mul c (u i.castSucc))) = y' i
        rw [F.add_comm (F.mul c (u i.castSucc)), F.add_assoc, add_right_neg, add_zero])
      have hz' := ih (fun v hv => h0 v (List.Mem.tail _ hv)) hz'0 (hyeq ▸ hy)
      have hz_eq : z = vAdd F (vSmul F c u) z' := funext (fun i => by
        change z i = F.add (F.mul c (u i)) (F.add (z i) (F.neg (F.mul c (u i))))
        rw [F.add_comm (z i), ← F.add_assoc, add_right_neg, F.zero_add])
      rw [hz_eq]; exact .cons c hz'

private theorem linIndep_proj {n : Nat} {us : List (Fin (n + 1) → k)}
    (h0 : ∀ u ∈ us, u (Fin.last n) = F.zero) (hli : LinIndep (vecSpace F (n + 1)) us) :
    LinIndep (vecSpace F n) (us.map (fun u i => u i.castSucc)) := by
  induction us with
  | nil => trivial
  | cons u _ ih =>
    exact ⟨fun hsp => hli.1 (inSpan_proj_lift (fun v hv => h0 v (List.Mem.tail _ hv)) (h0 u (List.Mem.head _)) hsp),
      ih (fun v hv => h0 v (List.Mem.tail _ hv)) hli.2⟩

private theorem linIndep_length_le :
    ∀ {n : Nat} (vs : List (Fin n → k)), LinIndep (vecSpace F n) vs → vs.length ≤ n
  | 0, [], _ => Nat.le_refl 0
  | 0, v :: _, hli =>
    False.elim (hli.1 ((funext (fun i => Fin.elim0 i) : v = vZero F) ▸ inSpan_zero (vecSpace F 0) _))
  | n + 1, vs, hli => by
    cases split_last_nonzero (F := F) vs with
    | inl hall =>
      have h := linIndep_length_le (vs.map (fun v i => v i.castSucc)) (linIndep_proj hall hli)
      rw [List.length_map] at h; exact Nat.le_trans h (Nat.le_succ n)
    | inr hex =>
      obtain ⟨pre, w, post, rfl, hw, hpost⟩ := hex
      let elim : (Fin (n + 1) → k) → (Fin (n + 1) → k) := fun v =>
        vAdd F v (vSmul F (F.neg (F.mul (v (Fin.last n)) (F.inv (w (Fin.last n))))) w)
      have hall0 : ∀ u ∈ pre.map elim ++ post, u (Fin.last n) = F.zero := fun u hu => by
        cases List.mem_append.mp hu with
        | inl h1 =>
          obtain ⟨v, _, rfl⟩ := List.mem_map.mp h1
          change F.add (v (Fin.last n)) (F.mul (F.neg (F.mul (v (Fin.last n)) (F.inv (w (Fin.last n))))) (w (Fin.last n))) = F.zero
          rw [neg_mul, F.mul_assoc, inv_mul_cancel F hw, mul_one, add_right_neg]
        | inr h2 => exact hpost u h2
      have hli' : LinIndep (vecSpace F (n + 1)) (pre.map elim ++ post) := by
        induction pre with
        | nil => exact hli.2
        | cons v pre ih =>
          refine ⟨fun hsp => ?_, ih hli.2 (fun u hu => hall0 u (List.Mem.tail _ hu))⟩
          have hsub : ∀ u ∈ pre.map elim ++ post, InSpan (vecSpace F (n + 1)) (pre ++ w :: post) u := fun u hu => by
            cases List.mem_append.mp hu with
            | inl h1 =>
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h1
              exact inSpan_add (vecSpace F (n + 1)) (inSpan_mem (vecSpace F (n + 1)) (List.mem_append.mpr (Or.inl hx)))
                (inSpan_smul (vecSpace F (n + 1)) _ (inSpan_mem (vecSpace F (n + 1)) (List.mem_append.mpr (Or.inr (List.Mem.head _)))))
            | inr h2 => exact inSpan_mem (vecSpace F (n + 1)) (List.mem_append.mpr (Or.inr (List.Mem.tail _ h2)))
          have hv := inSpan_add (vecSpace F (n + 1)) (inSpan_subset (vecSpace F (n + 1)) hsub hsp)
            (inSpan_smul (vecSpace F (n + 1)) (F.mul (v (Fin.last n)) (F.inv (w (Fin.last n))))
              (inSpan_mem (vecSpace F (n + 1)) (List.mem_append.mpr (Or.inr (List.Mem.head _)))))
          have heq : vAdd F (elim v) (vSmul F (F.mul (v (Fin.last n)) (F.inv (w (Fin.last n)))) w) = v := funext (fun i => by
            change F.add (F.add (v i) (F.mul (F.neg _) (w i))) (F.mul _ (w i)) = v i
            rw [F.add_assoc, neg_mul, F.add_left_neg, add_zero])
          change InSpan (vecSpace F (n + 1)) (pre ++ w :: post) (vAdd F (elim v) (vSmul F _ w)) at hv
          rw [heq] at hv; exact hli.1 hv
      have h := linIndep_length_le ((pre.map elim ++ post).map (fun u i => u i.castSucc)) (linIndep_proj hall0 hli')
      rw [List.length_map, List.length_append, List.length_map] at h
      rw [List.length_append]; exact Nat.succ_le_succ h

private theorem maximal_basis {n : Nat} (W : (Fin n → k) → Prop) :
    ∀ (d : Nat) (acc : List (Fin n → k)),
      LinIndep (vecSpace F n) acc → (∀ v ∈ acc, W v) →
      (∀ vs, LinIndep (vecSpace F n) vs → (∀ v ∈ vs, W v) → vs.length ≤ acc.length + d) →
      ∃ ws, LinIndep (vecSpace F n) ws ∧ (∀ v ∈ ws, W v) ∧ ∀ u, W u → InSpan (vecSpace F n) ws u
  | 0, acc, hli, hW, hbound =>
    ⟨acc, hli, hW, fun u hu => Classical.byContradiction fun hnot =>
      Nat.not_succ_le_self acc.length (hbound (u :: acc) ⟨hnot, hli⟩
        (fun v hv => by cases hv with | head => exact hu | tail _ hv' => exact hW v hv'))⟩
  | d + 1, acc, hli, hW, hbound => by
    cases Classical.em (∀ u, W u → InSpan (vecSpace F n) acc u) with
    | inl hall => exact ⟨acc, hli, hW, hall⟩
    | inr hnotall =>
      have hex : ∃ u, W u ∧ ¬ InSpan (vecSpace F n) acc u :=
        Classical.byContradiction fun hno => hnotall (fun u hu => Classical.byContradiction fun hnot => hno ⟨u, hu, hnot⟩)
      obtain ⟨u, hu, hnot⟩ := hex
      exact maximal_basis W d (u :: acc) ⟨hnot, hli⟩
        (fun v hv => by cases hv with | head => exact hu | tail _ hv' => exact hW v hv')
        (fun vs hli' hW' => by
          have h := hbound vs hli' hW'
          change vs.length ≤ (acc.length + 1) + d; rw [Nat.add_right_comm]; exact h)
end LinAlg

section Descent
variable {k K : Type} {Fk : FieldLike k} {FK : FieldLike K}

private theorem hasCoord_finSum_ext (E : FieldExt Fk FK) {bs : List K} {j : Nat} (hj : j < bs.length)
    {m : Nat} (a : Fin m → k) (y : Fin m → K) (c : Fin m → k)
    (hy : ∀ i, HasCoord (extSpace E) bs j (y i) (c i)) :
    HasCoord (extSpace E) bs j (finSum FK (fun i => FK.mul (E.ι (a i)) (y i)))
      (finSum Fk (fun i => Fk.mul (a i) (c i))) := by
  induction m with
  | zero => exact hasCoord_zero (extSpace E) hj
  | succ m ih => exact hasCoord_add (extSpace E) (ih (fun i => a i.castSucc) (fun i => y i.castSucc)
      (fun i => c i.castSucc) (fun i => hy i.castSucc)) (hasCoord_smul (extSpace E) (a (Fin.last m)) (hy (Fin.last m)))

private theorem hasCoord_finSum_vec {n m : Nat} {bs : List (Fin n → k)} {j : Nat} (hj : j < bs.length)
    (a : Fin m → k) (y : Fin m → Fin n → k) (c : Fin m → k)
    (hy : ∀ i, HasCoord (vecSpace Fk n) bs j (y i) (c i)) :
    HasCoord (vecSpace Fk n) bs j (fun l => finSum Fk (fun i => Fk.mul (a i) (y i l)))
      (finSum Fk (fun i => Fk.mul (a i) (c i))) := by
  induction m with
  | zero => exact hasCoord_zero (vecSpace Fk n) hj
  | succ m ih => exact hasCoord_add (vecSpace Fk n) (ih (fun i => a i.castSucc) (fun i => y i.castSucc)
      (fun i => c i.castSucc) (fun i => hy i.castSucc)) (hasCoord_smul (vecSpace Fk n) (a (Fin.last m)) (hy (Fin.last m)))

private theorem comm_ortho_char {n : Nat} (A : FinDimAlg Fk n) {u : Fin n → k}
    (hortho : ∀ ψ : Fin n → k,
      (∀ w, InCommSubspace A w → finSum Fk (fun l => Fk.mul (ψ l) (w l)) = Fk.zero) →
      finSum Fk (fun l => Fk.mul (ψ l) (u l)) = Fk.zero) :
    InCommSubspace A u := Classical.byContradiction fun hnot => by
  obtain ⟨ws, hli_ws, hws_mem, hws_cov⟩ := maximal_basis (F := Fk) (InCommSubspace A) n [] trivial
    (fun _ h => nomatch h) (fun vs hli _ => by simpa using linIndep_length_le vs hli)
  have hu_not : ¬ InSpan (vecSpace Fk n) ws u := fun hsp =>
    hnot (inSpan_subspace (vecSpace Fk n) InCommSubspace.zero (fun _ _ => InCommSubspace.add) (fun c _ => InCommSubspace.smul c) hws_mem hsp)
  obtain ⟨pre, hli_bs, hcov_std⟩ := extend_basis (vecSpace Fk n) (finList (basisVec Fk)) (u :: ws) ⟨hu_not, hli_ws⟩
  let bs := pre ++ u :: ws
  have hj : pre.length < bs.length := by rw [List.length_append]; exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
  have hbasis_hc : ∀ i : Fin n, ∃ c, HasCoord (vecSpace Fk n) bs pre.length (basisVec Fk i) c :=
    fun i => hasCoord_exists (vecSpace Fk n) hj (hcov_std _ (mem_finList (basisVec Fk) i))
  let ψ : Fin n → k := fun i => Classical.choose (hbasis_hc i)
  have hdot : ∀ v : Fin n → k, HasCoord (vecSpace Fk n) bs pre.length v (finSum Fk (fun i => Fk.mul (ψ i) (v i))) := fun v => by
    have hv : v = fun l => finSum Fk (fun i => Fk.mul (v i) (basisVec Fk i l)) := funext (fun l => by
      rw [finSum_congr Fk (g := fun i => if i = l then v l else Fk.zero) (fun i => by
        by_cases h : i = l
        · subst h; change Fk.mul (v i) (if i = i then Fk.one else Fk.zero) = _; rw [if_pos rfl, if_pos rfl, mul_one]
        · change Fk.mul (v i) (if l = i then Fk.one else Fk.zero) = _; rw [if_neg (fun h' => h h'.symm), if_neg h, mul_zero]), finSum_ite_eq])
    have hc := hasCoord_finSum_vec (Fk := Fk) hj v (basisVec Fk) ψ (fun i => Classical.choose_spec (hbasis_hc i))
    rw [← hv, finSum_congr Fk (fun i => Fk.mul_comm (v i) (ψ i))] at hc; exact hc
  have hψ_ortho : ∀ w, InCommSubspace A w → finSum Fk (fun l => Fk.mul (ψ l) (w l)) = Fk.zero := fun w hw =>
    hasCoord_unique (vecSpace Fk n) hli_bs (hdot w) (hasCoord_append_post (vecSpace Fk n) pre u ws (hws_cov w hw))
  have h1 : finSum Fk (fun l => Fk.mul (ψ l) (u l)) = Fk.one :=
    hasCoord_unique (vecSpace Fk n) hli_bs (hdot u) (hasCoord_append_self (vecSpace Fk n) pre u ws)
  exact Fk.zero_ne_one ((hortho ψ hψ_ortho).symm.trans h1)

private theorem tensor_ortho (E : FieldExt Fk FK) {n : Nat} {W : (Fin n → k) → Prop}
    {ψ : Fin n → k} (hψ : ∀ w, W w → finSum Fk (fun l => Fk.mul (ψ l) (w l)) = Fk.zero)
    {y : Fin n → K} (hy : InTensorSubspace E W y) :
    finSum FK (fun l => FK.mul (E.ι (ψ l)) (y l)) = FK.zero := by
  induction hy with
  | zero =>
    change finSum FK (fun l => FK.mul (E.ι (ψ l)) FK.zero) = FK.zero
    rw [finSum_congr FK (g := fun _ => FK.zero) (fun _ => mul_zero FK _), finSum_zero]
  | pure c hw =>
    rename_i w
    calc finSum FK (fun l => FK.mul (E.ι (ψ l)) (FK.mul c (E.ι (w l))))
        = finSum FK (fun l => FK.mul c (E.ι (Fk.mul (ψ l) (w l)))) :=
          finSum_congr FK (fun l => by rw [E.map_mul, ← FK.mul_assoc, FK.mul_comm (E.ι (ψ l)) c, FK.mul_assoc])
      _ = FK.mul c (E.ι (finSum Fk (fun l => Fk.mul (ψ l) (w l)))) := by rw [← finSum_mul_left, ext_map_finSum]
      _ = FK.zero := by rw [hψ w hw, E.map_zero, mul_zero]
  | add _ _ ih1 ih2 =>
    change finSum FK (fun l => FK.mul (E.ι (ψ l)) (FK.add _ _)) = FK.zero
    rw [finSum_congr FK (fun l => FK.left_distrib (E.ι (ψ l)) _ _), finSum_add, ih1, ih2, FK.zero_add]

private theorem descent_nonzero_ideal (E : FieldExt Fk FK) {n : Nat} (A : FinDimAlg Fk n)
    {S : (Fin n → K) → Prop} (hS : IsNonzeroExtRightIdeal E A S)
    (hsub : ∀ x, S x → InTensorSubspace E (InCommSubspace A) x) :
    ∃ I : (Fin n → k) → Prop, IsNonzeroRightIdeal A I ∧ ∀ u, I u → InCommSubspace A u := by
  obtain ⟨hSid, x, hxS, hxne⟩ := hS
  have hex_i0 : ∃ i₀ : Fin n, x i₀ ≠ FK.zero :=
    Classical.byContradiction fun hno => hxne (funext fun i => Classical.byContradiction fun hne => hno ⟨i, hne⟩)
  obtain ⟨i₀, hi₀⟩ := hex_i0
  have hli_single : LinIndep (extSpace E) [x i₀] :=
    ⟨fun h => by generalize hz : x i₀ = z at h; cases h; exact hi₀ hz, trivial⟩
  obtain ⟨pre, hli_bs, hcov_x⟩ := extend_basis (extSpace E) (finList x) [x i₀] hli_single
  let bs := pre ++ [x i₀]
  have hj : pre.length < bs.length := by rw [List.length_append]; exact Nat.lt_add_of_pos_right (Nat.succ_pos 0)
  have hx_hc : ∀ i : Fin n, ∃ c, HasCoord (extSpace E) bs pre.length (x i) c :=
    fun i => hasCoord_exists (extSpace E) hj (hcov_x (x i) (mem_finList x i))
  let u₀ : Fin n → k := fun i => Classical.choose (hx_hc i)
  have hu₀ : ∀ i : Fin n, HasCoord (extSpace E) bs pre.length (x i) (u₀ i) := fun i => Classical.choose_spec (hx_hc i)
  let I : (Fin n → k) → Prop := fun u => ∃ a : Fin n → k, u = scMul Fk A.sc u₀ a
  refine ⟨I, ⟨⟨⟨vZero Fk, funext fun l => ?_⟩, ?_, ?_, ?_⟩, u₀, ⟨A.one, (A.mul_one u₀).symm⟩, ?_⟩, ?_⟩
  · change Fk.zero = finSum Fk (fun i => finSum Fk (fun j => Fk.mul (Fk.mul (u₀ i) Fk.zero) (A.sc i j l)))
    rw [finSum_congr Fk (g := fun _ => Fk.zero) (fun _ => by
      rw [finSum_congr Fk (g := fun _ => Fk.zero) (fun _ => by rw [mul_zero, zero_mul]), finSum_zero]), finSum_zero]
  · rintro u v ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨vAdd Fk a b, funext fun l => ?_⟩
    change Fk.add (finSum Fk _) (finSum Fk _) = finSum Fk _
    rw [← finSum_add]; refine finSum_congr Fk (fun i => ?_)
    rw [← finSum_add]; exact finSum_congr Fk (fun j => by rw [← right_distrib, ← Fk.left_distrib]; rfl)
  · rintro c u ⟨a, rfl⟩
    refine ⟨vSmul Fk c a, funext fun l => ?_⟩
    change Fk.mul c (finSum Fk _) = finSum Fk _
    rw [finSum_mul_left]; refine finSum_congr Fk (fun i => ?_)
    rw [finSum_mul_left]; exact finSum_congr Fk (fun j => by rw [← Fk.mul_assoc, ← Fk.mul_assoc, Fk.mul_comm c (u₀ i), Fk.mul_assoc (u₀ i)]; rfl)
  · rintro u b ⟨a, rfl⟩; exact ⟨scMul Fk A.sc a b, A.mul_assoc u₀ a b⟩
  · intro h0
    have h1 : u₀ i₀ = Fk.one := hasCoord_unique (extSpace E) hli_bs (hu₀ i₀) (hasCoord_append_self (extSpace E) pre (x i₀) [])
    exact Fk.zero_ne_one ((congrFun h0 i₀).symm.trans h1)
  · rintro u ⟨a, rfl⟩
    let y : Fin n → K := extMul E A x (fun j => E.ι (a j))
    have hy_hc : ∀ l : Fin n, HasCoord (extSpace E) bs pre.length (y l) (scMul Fk A.sc u₀ a l) := fun l => by
      have hyl : y l = finSum FK (fun i => FK.mul (E.ι (finSum Fk (fun j => Fk.mul (a j) (A.sc i j l)))) (x i)) := by
        change finSum FK (fun i => finSum FK (fun j => FK.mul (FK.mul (x i) (E.ι (a j))) (E.ι (A.sc i j l)))) = _
        refine finSum_congr FK (fun i => ?_); rw [ext_map_finSum, finSum_mul_right]
        exact finSum_congr FK (fun j => by rw [E.map_mul, FK.mul_assoc, FK.mul_comm (x i)])
      have hul : scMul Fk A.sc u₀ a l = finSum Fk (fun i => Fk.mul (finSum Fk (fun j => Fk.mul (a j) (A.sc i j l))) (u₀ i)) := by
        change finSum Fk (fun i => finSum Fk (fun j => Fk.mul (Fk.mul (u₀ i) (a j)) (A.sc i j l))) = _
        refine finSum_congr Fk (fun i => ?_); rw [finSum_mul_right]
        exact finSum_congr Fk (fun j => by rw [Fk.mul_assoc, Fk.mul_comm (u₀ i)])
      rw [hyl, hul]; exact hasCoord_finSum_ext E hj (fun i => finSum Fk (fun j => Fk.mul (a j) (A.sc i j l))) x u₀ hu₀
    refine comm_ortho_char A (fun ψ hψ => ?_)
    have hsum_hc := hasCoord_finSum_ext E hj ψ y (scMul Fk A.sc u₀ a) hy_hc
    rw [tensor_ortho E hψ (hsub y (hSid.2.2.2 x (fun j => E.ι (a j)) hxS))] at hsum_hc
    exact hasCoord_unique (extSpace E) hli_bs hsum_hc (hasCoord_zero (extSpace E) hj)

private theorem minimal_right_ideal_of_nonzero {n : Nat} (A : FinDimAlg Fk n) :
    ∀ (d : Nat) (I : (Fin n → k) → Prop), IsNonzeroRightIdeal A I →
      (∀ vs, LinIndep (vecSpace Fk n) vs → (∀ v ∈ vs, I v) → vs.length ≤ d) →
      ∃ L, IsMinimalRightIdeal A L ∧ ∀ u, L u → I u
  | 0, I, ⟨_, u, huI, hune⟩, hbound => by
    have hli : LinIndep (vecSpace Fk n) [u] := ⟨fun h => by generalize hz : u = z at h; cases h; exact hune hz, trivial⟩
    exact False.elim (Nat.not_succ_le_zero 0 (hbound [u] hli (fun v hv => by cases hv with | head => exact huI | tail _ h => nomatch h)))
  | d + 1, I, hI, hbound => by
    cases Classical.em (IsMinimalRightIdeal A I) with
    | inl hmin => exact ⟨I, hmin, fun _ hu => hu⟩
    | inr hnotmin =>
      have hex : ∃ J, IsNonzeroRightIdeal A J ∧ (∀ u, J u → I u) ∧ ∃ w, I w ∧ ¬ J w :=
        Classical.byContradiction fun hno => hnotmin ⟨hI, fun J hJ hsub u huI =>
          Classical.byContradiction fun hnot => hno ⟨J, hJ, hsub, u, huI, hnot⟩⟩
      obtain ⟨J, hJ, hsub, w, hwI, hwJ⟩ := hex
      have hboundJ : ∀ vs, LinIndep (vecSpace Fk n) vs → (∀ v ∈ vs, J v) → vs.length ≤ d := fun vs hli hvs => by
        have hw_not : ¬ InSpan (vecSpace Fk n) vs w := fun hsp =>
          hwJ (inSpan_subspace (vecSpace Fk n) hJ.1.1 hJ.1.2.1 hJ.1.2.2.1 hvs hsp)
        exact Nat.le_of_succ_le_succ (hbound (w :: vs) ⟨hw_not, hli⟩
          (fun v hv => by cases hv with | head => exact hwI | tail _ hv' => exact hsub v (hvs v hv')))
      obtain ⟨L, hLmin, hLsub⟩ := minimal_right_ideal_of_nonzero A d J hJ hboundJ
      exact ⟨L, hLmin, fun u hu => hsub u (hLsub u hu)⟩
end Descent

end OMA.S_mo_289045

open OMA.S_mo_289045 in
theorem OMA.solution : type_of% @OMA.S_mo_289045.main := by
  intro k K Fk FK E n A
  refine ⟨fun _ => ⟨extComm_to_tensor E A, tensor_to_extComm E A⟩, ?_, ?_⟩
  · intro S hS hsub
    obtain ⟨I, hI, hIsub⟩ := descent_nonzero_ideal E A hS hsub
    obtain ⟨L, hLmin, hLsub⟩ := minimal_right_ideal_of_nonzero A n I hI (fun vs hli _ => linIndep_length_le vs hli)
    exact ⟨L, hLmin, fun u hu => hIsub u (hLsub u hu)⟩
  · intro hno S hS hSsub
    obtain ⟨I, hI, hIsub⟩ := descent_nonzero_ideal E A hS (fun x hx => extComm_to_tensor E A (hSsub x hx))
    exact hno I hI hIsub
