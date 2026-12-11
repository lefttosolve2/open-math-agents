import OMAStatements.S_mo_463382

namespace OMA.S_mo_463382

universe u

section AbGrpAlgebra

private theorem AbGrp.add_right_neg (A : AbGrp.{u}) (x : A.Carrier) :
    A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem AbGrp.neg_zero (A : AbGrp.{u}) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [A.add_zero] at h
  exact h

private theorem AbGrp.neg_neg (A : AbGrp.{u}) (x : A.Carrier) :
    A.neg (A.neg x) = x := by
  have h := A.add_left_neg (A.neg x)
  have h2 := congrArg (fun z => A.add z x) h
  rw [A.zero_add, A.add_assoc, A.add_left_neg, A.add_zero] at h2
  exact h2

private theorem AbGrp.neg_add (A : AbGrp.{u}) (x y : A.Carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  have h1 : A.add (A.add (A.neg x) (A.neg y)) (A.add x y) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc (A.neg y), A.add_comm (A.neg y) x, A.add_assoc x,
        A.add_left_neg, A.add_zero, A.add_left_neg]
  have h2 := congrArg (fun z => A.add z (A.neg (A.add x y))) h1
  rw [A.zero_add, A.add_assoc, A.add_right_neg, A.add_zero] at h2
  exact h2.symm

private theorem AbGrp.add_left_cancel (A : AbGrp.{u}) {a b c : A.Carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have h2 := congrArg (fun z => A.add (A.neg a) z) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h2
  exact h2

private theorem AbGrp.sub_eq_zero_iff (A : AbGrp.{u}) (x y : A.Carrier) :
    A.add x (A.neg y) = A.zero ↔ x = y := by
  constructor
  · intro h
    have h2 := congrArg (fun z => A.add z y) h
    rw [A.zero_add, A.add_assoc, A.add_left_neg, A.add_zero] at h2
    exact h2
  · intro h
    subst h
    exact A.add_right_neg x

private theorem AbHom.ext {A B : AbGrp.{u}} {f g : AbHom A B}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr
  funext x
  exact h x

private theorem AbHom.map_zero {A B : AbGrp.{u}} (f : AbHom A B) :
    f.toFun A.zero = B.zero := by
  have h := f.map_add A.zero A.zero
  rw [A.add_zero] at h
  have h2 : B.add (f.toFun A.zero) B.zero = B.add (f.toFun A.zero) (f.toFun A.zero) := by
    rw [B.add_zero]
    exact h
  exact (B.add_left_cancel h2).symm

private theorem AbHom.map_neg {A B : AbGrp.{u}} (f : AbHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have h := f.map_add (A.neg x) x
  rw [A.add_left_neg, f.map_zero] at h
  have h2 := congrArg (fun z => B.add z (B.neg (f.toFun x))) h
  rw [B.zero_add, B.add_assoc, B.add_right_neg, B.add_zero] at h2
  exact h2.symm

private theorem AbHom.map_sub {A B : AbGrp.{u}} (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (A.add x (A.neg y)) = B.add (f.toFun x) (B.neg (f.toFun y)) := by
  rw [f.map_add, f.map_neg]

private theorem nsmul_add_right (A : AbGrp.{u}) (n : Nat) (x y : A.Carrier) :
    nsmul n (A.add x y) = A.add (nsmul n x) (nsmul n y) := by
  induction n with
  | zero => exact (A.add_zero A.zero).symm
  | succ k ih =>
    dsimp only [nsmul]
    rw [ih, A.add_assoc, ← A.add_assoc (nsmul k y), A.add_comm (nsmul k y) x,
        A.add_assoc x, ← A.add_assoc]

private theorem nsmul_neg (A : AbGrp.{u}) (n : Nat) (x : A.Carrier) :
    nsmul n (A.neg x) = A.neg (nsmul n x) := by
  induction n with
  | zero => exact (A.neg_zero).symm
  | succ k ih => dsimp only [nsmul]; rw [ih, A.neg_add]

private theorem AbHom.map_nsmul {A B : AbGrp.{u}} (f : AbHom A B) (n : Nat) (x : A.Carrier) :
    f.toFun (nsmul n x) = nsmul n (f.toFun x) := by
  induction n with
  | zero => exact f.map_zero
  | succ k ih => dsimp only [nsmul]; rw [f.map_add, ih]

private def AbHom.zero (A B : AbGrp.{u}) : AbHom A B where
  toFun _ := B.zero
  map_add _ _ := (B.add_zero B.zero).symm

private def AbHom.neg {A B : AbGrp.{u}} (f : AbHom A B) : AbHom A B where
  toFun x := B.neg (f.toFun x)
  map_add x y := by rw [f.map_add, B.neg_add]

private def AbHom.sub {A B : AbGrp.{u}} (f g : AbHom A B) : AbHom A B :=
  AbHom.add f (AbHom.neg g)

private theorem AddFunctor.map_zero_hom (F : AddFunctor.{u}) (A B : AbGrp.{u}) :
    F.map (AbHom.zero A B) = AbHom.zero (F.obj A) (F.obj B) := by
  have h1 : AbHom.add (AbHom.zero A B) (AbHom.zero A B) = AbHom.zero A B := by
    apply AbHom.ext; intro x; exact B.add_zero B.zero
  have h2 := congrArg F.map h1
  rw [F.map_add] at h2
  apply AbHom.ext
  intro x
  have hx := congrArg (fun g => g.toFun x) h2
  dsimp only [AbHom.add, AbHom.zero] at hx ⊢
  have hx' : (F.obj B).add ((F.map (AbHom.zero A B)).toFun x) ((F.map (AbHom.zero A B)).toFun x) =
      (F.obj B).add ((F.map (AbHom.zero A B)).toFun x) (F.obj B).zero := by
    rw [(F.obj B).add_zero]; exact hx
  exact (F.obj B).add_left_cancel hx'

private theorem AddFunctor.map_neg_hom (F : AddFunctor.{u}) {A B : AbGrp.{u}} (f : AbHom A B) :
    F.map (AbHom.neg f) = AbHom.neg (F.map f) := by
  have h1 : AbHom.add (AbHom.neg f) f = AbHom.zero A B := by
    apply AbHom.ext; intro x; exact B.add_left_neg (f.toFun x)
  have h2 := congrArg F.map h1
  rw [F.map_add, F.map_zero_hom] at h2
  apply AbHom.ext
  intro x
  have hx := congrArg (fun g => g.toFun x) h2
  dsimp only [AbHom.add, AbHom.zero, AbHom.neg] at hx ⊢
  have h3 := congrArg (fun z => (F.obj B).add z ((F.obj B).neg ((F.map f).toFun x))) hx
  rw [(F.obj B).zero_add, (F.obj B).add_assoc, (F.obj B).add_right_neg, (F.obj B).add_zero] at h3
  exact h3

private theorem AddFunctor.map_sub_hom (F : AddFunctor.{u}) {A B : AbGrp.{u}} (f g : AbHom A B) :
    F.map (AbHom.sub f g) = AbHom.sub (F.map f) (F.map g) := by
  dsimp only [AbHom.sub]
  rw [F.map_add, F.map_neg_hom]

private def AbIso.symm {A B : AbGrp.{u}} (e : AbIso A B) : AbIso B A where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

private def AbIso.trans {A B C : AbGrp.{u}} (e₁ : AbIso A B) (e₂ : AbIso B C) : AbIso A C where
  toHom := AbHom.comp e₂.toHom e₁.toHom
  invHom := AbHom.comp e₁.invHom e₂.invHom
  left_inv x := by dsimp only [AbHom.comp]; rw [e₂.left_inv, e₁.left_inv]
  right_inv z := by dsimp only [AbHom.comp]; rw [e₁.right_inv, e₂.right_inv]

private noncomputable def abIsoOfBijective {A B : AbGrp.{u}} (f : AbHom A B)
    (hinj : IsInjective f) (hsurj : IsSurjective f) : AbIso A B where
  toHom := f
  invHom :=
    { toFun := fun y => Classical.choose (hsurj y)
      map_add := fun y₁ y₂ => by
        apply hinj
        rw [f.map_add,
            Classical.choose_spec (hsurj (B.add y₁ y₂)),
            Classical.choose_spec (hsurj y₁),
            Classical.choose_spec (hsurj y₂)] }
  left_inv x := by
    apply hinj
    exact Classical.choose_spec (hsurj (f.toFun x))
  right_inv y := Classical.choose_spec (hsurj y)

private theorem isZeroAb_of_iso {A B : AbGrp.{u}} (e : AbIso A B) (hB : IsZeroAb B) :
    IsZeroAb A := by
  intro x
  have h := hB (e.toHom.toFun x)
  calc
    x = e.invHom.toFun (e.toHom.toFun x) := (e.left_inv x).symm
    _ = e.invHom.toFun B.zero := congrArg e.invHom.toFun h
    _ = A.zero := e.invHom.map_zero

private def ZeroAb : AbGrp.{u} where
  Carrier := PUnit.{u + 1}
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  add_comm _ _ := rfl
  add_left_neg _ := rfl

private theorem isProjective_zeroAb : IsProjective ZeroAb.{u} := by
  intro A B p _ f
  refine ⟨AbHom.zero ZeroAb A, ?_⟩
  intro x
  dsimp only [AbHom.zero]
  rw [p.map_zero]
  have hx : x = ZeroAb.zero := rfl
  rw [hx, f.map_zero]

private theorem AddFunctor.isZero_zeroAb (F : AddFunctor.{u}) :
    IsZeroAb (F.obj ZeroAb.{u}) := by
  have hid : AbHom.id ZeroAb.{u} = AbHom.zero ZeroAb.{u} ZeroAb.{u} := by
    apply AbHom.ext; intro _; rfl
  have h := congrArg F.map hid
  rw [F.map_id, F.map_zero_hom] at h
  intro x
  exact congrArg (fun g => g.toFun x) h

/-- Kernel subgroup of an abelian group homomorphism. -/
private def KernelGrp {A B : AbGrp.{u}} (f : AbHom A B) : AbGrp.{u} where
  Carrier := { x : A.Carrier // f.toFun x = B.zero }
  zero := ⟨A.zero, f.map_zero⟩
  add a b := ⟨A.add a.val b.val, by rw [f.map_add, a.property, b.property, B.add_zero]⟩
  neg a := ⟨A.neg a.val, by rw [f.map_neg, a.property, B.neg_zero]⟩
  add_assoc a b c := Subtype.ext (A.add_assoc a.val b.val c.val)
  zero_add a := Subtype.ext (A.zero_add a.val)
  add_zero a := Subtype.ext (A.add_zero a.val)
  add_comm a b := Subtype.ext (A.add_comm a.val b.val)
  add_left_neg a := Subtype.ext (A.add_left_neg a.val)

private def kerIncl {A B : AbGrp.{u}} (f : AbHom A B) : AbHom (KernelGrp f) A where
  toFun x := x.val
  map_add _ _ := rfl

private theorem kerIncl_inj {A B : AbGrp.{u}} (f : AbHom A B) : IsInjective (kerIncl f) := by
  intro x y h
  exact Subtype.ext h

private theorem isExactAt_kerIncl {A B : AbGrp.{u}} (f : AbHom A B) :
    IsExactAt (kerIncl f) f := by
  constructor
  · intro a; exact a.property
  · intro b hb; exact ⟨⟨b, hb⟩, rfl⟩

end AbGrpAlgebra

section FreeAbelianGroup

/-- Integer scalar multiplication in an abelian group. -/
private def zsmul (A : AbGrp.{u}) : Int → A.Carrier → A.Carrier
  | Int.ofNat n, x => nsmul n x
  | Int.negSucc n, x => A.neg (nsmul (n + 1) x)

private theorem zsmul_one_left (A : AbGrp.{u}) (x : A.Carrier) :
    zsmul A 1 x = x := by
  change A.add A.zero x = x
  exact A.zero_add x

private theorem zsmul_succ_left (A : AbGrp.{u}) (k : Int) (x : A.Carrier) :
    zsmul A (k + 1) x = A.add (zsmul A k x) x := by
  cases k with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      change A.zero = A.add (A.neg (A.add A.zero x)) x
      rw [A.zero_add, A.add_left_neg]
    | succ m =>
      have heq : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [heq]
      change A.neg (nsmul (m + 1) x) = A.add (A.neg (A.add (nsmul (m + 1) x) x)) x
      rw [A.neg_add, A.add_assoc, A.add_left_neg, A.add_zero]

private theorem zsmul_pred_left (A : AbGrp.{u}) (k : Int) (x : A.Carrier) :
    zsmul A (k - 1) x = A.add (zsmul A k x) (A.neg x) := by
  have h := zsmul_succ_left A (k - 1) x
  have heq : k - 1 + 1 = k := by omega
  rw [heq] at h
  have h2 := congrArg (fun z => A.add z (A.neg x)) h
  rw [A.add_assoc, A.add_right_neg, A.add_zero] at h2
  exact h2.symm

private theorem zsmul_add_left (A : AbGrp.{u}) (a b : Int) (x : A.Carrier) :
    zsmul A (a + b) x = A.add (zsmul A a x) (zsmul A b x) := by
  cases b with
  | ofNat n =>
    induction n with
    | zero =>
      have h0 : a + Int.ofNat 0 = a := Int.add_zero a
      rw [h0]
      exact (A.add_zero _).symm
    | succ k ih =>
      have h1 : a + Int.ofNat (k + 1) = (a + Int.ofNat k) + 1 := (Int.add_assoc a (Int.ofNat k) 1).symm
      rw [h1, zsmul_succ_left, ih, A.add_assoc]
      rfl
  | negSucc n =>
    induction n with
    | zero =>
      have h1 : a + Int.negSucc 0 = a - 1 := by omega
      rw [h1, zsmul_pred_left]
      change A.add (zsmul A a x) (A.neg x) = A.add (zsmul A a x) (A.neg (A.add A.zero x))
      rw [A.zero_add]
    | succ k ih =>
      have h1 : a + Int.negSucc (k + 1) = (a + Int.negSucc k) - 1 := by omega
      rw [h1, zsmul_pred_left, ih, A.add_assoc]
      congr 1
      change A.add (A.neg (nsmul (k + 1) x)) (A.neg x) = A.neg (A.add (nsmul (k + 1) x) x)
      exact (A.neg_add _ _).symm

/-- Free abelian group on a type `S`, represented as finitely supported functions `S → Int`. -/
private def FreeAb (S : Type u) : AbGrp.{u} where
  Carrier := { f : S → Int // ∃ l : List S, ∀ s, f s ≠ 0 → s ∈ l }
  zero := ⟨fun _ => 0, ⟨[], fun _ h => False.elim (h rfl)⟩⟩
  add f g := ⟨fun s => f.val s + g.val s, by
    rcases f.property with ⟨lf, hlf⟩
    rcases g.property with ⟨lg, hlg⟩
    refine ⟨lf ++ lg, fun s hs => ?_⟩
    by_cases hf : f.val s = 0
    · have hg : g.val s ≠ 0 := by intro hg; apply hs; dsimp only; rw [hf, hg]; rfl
      exact List.mem_append_right lf (hlg s hg)
    · exact List.mem_append_left lg (hlf s hf)⟩
  neg f := ⟨fun s => -f.val s, by
    rcases f.property with ⟨lf, hlf⟩
    refine ⟨lf, fun s hs => hlf s (fun h0 => hs (by dsimp only; rw [h0]; rfl))⟩⟩
  add_assoc a b c := Subtype.ext (funext fun s => Int.add_assoc (a.val s) (b.val s) (c.val s))
  zero_add a := Subtype.ext (funext fun s => Int.zero_add (a.val s))
  add_zero a := Subtype.ext (funext fun s => Int.add_zero (a.val s))
  add_comm a b := Subtype.ext (funext fun s => Int.add_comm (a.val s) (b.val s))
  add_left_neg a := Subtype.ext (funext fun s => Int.add_left_neg (a.val s))

private noncomputable def freeSingle {S : Type u} (s : S) : (FreeAb S).Carrier :=
  letI : DecidableEq S := fun a b => Classical.propDecidable (a = b)
  ⟨fun t => if t = s then 1 else 0,
   ⟨[s], fun t ht => by
     by_cases hts : t = s
     · subst hts; exact List.mem_cons_self
     · exfalso; apply ht; simp [hts]⟩⟩

private theorem freeAb_nsmul_val {S : Type u} (n : Nat) (f : (FreeAb S).Carrier) (s : S) :
    (nsmul n f).val s = (n : Int) * f.val s := by
  induction n with
  | zero => simp [nsmul, FreeAb]
  | succ k ih =>
    change (nsmul k f).val s + f.val s = ((k + 1 : Nat) : Int) * f.val s
    rw [ih]
    have h : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [h, Int.add_mul, Int.one_mul]

private theorem freeAb_torsionFree {S : Type u} {n : Nat} (hn : 1 ≤ n)
    (f : (FreeAb S).Carrier) (hf : nsmul n f = (FreeAb S).zero) : f = (FreeAb S).zero := by
  apply Subtype.ext
  funext s
  have h := congrArg (fun g : (FreeAb S).Carrier => g.val s) hf
  rw [freeAb_nsmul_val] at h
  change (n : Int) * f.val s = 0 at h
  rcases Int.mul_eq_zero.mp h with hn0 | hfs
  · omega
  · exact hfs

private inductive ListNodup {α : Type u} : List α → Prop
  | nil : ListNodup []
  | cons {a : α} {l : List α} : a ∉ l → ListNodup l → ListNodup (a :: l)

private noncomputable def listDedup {α : Type u} : List α → List α
  | [] => []
  | a :: l =>
    letI : DecidableEq α := fun a b => Classical.propDecidable (a = b)
    let rest := listDedup l
    if a ∈ rest then rest else a :: rest

private theorem mem_listDedup {α : Type u} (x : α) (l : List α) :
    x ∈ listDedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [listDedup]
  | cons a tl ih =>
    have : DecidableEq α := fun a b => Classical.propDecidable (a = b)
    dsimp only [listDedup]
    by_cases h : a ∈ listDedup tl
    · rw [if_pos h]
      constructor
      · intro hx; exact List.mem_cons_of_mem a (ih.mp hx)
      · intro hx
        rcases List.mem_cons.mp hx with rfl | htl
        · exact h
        · exact ih.mpr htl
    · rw [if_neg h]
      constructor
      · intro hx
        rcases List.mem_cons.mp hx with rfl | htl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (ih.mp htl)
      · intro hx
        rcases List.mem_cons.mp hx with rfl | htl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (ih.mpr htl)

private theorem nodup_listDedup {α : Type u} (l : List α) : ListNodup (listDedup l) := by
  induction l with
  | nil => exact ListNodup.nil
  | cons a tl ih =>
    have : DecidableEq α := fun a b => Classical.propDecidable (a = b)
    dsimp only [listDedup]
    by_cases h : a ∈ listDedup tl
    · rw [if_pos h]; exact ih
    · rw [if_neg h]; exact ListNodup.cons h ih

private noncomputable def listErase {α : Type u} (x : α) : List α → List α
  | [] => []
  | a :: l =>
    letI : DecidableEq α := fun a b => Classical.propDecidable (a = b)
    if a = x then l else a :: listErase x l

private theorem mem_listErase_of_nodup {α : Type u} {x y : α} {l : List α}
    (hnd : ListNodup l) : y ∈ listErase x l ↔ y ∈ l ∧ y ≠ x := by
  induction hnd with
  | nil => simp [listErase]
  | @cons a tl hnot _ ih =>
    have : DecidableEq α := fun a b => Classical.propDecidable (a = b)
    dsimp only [listErase]
    by_cases hax : a = x
    · rw [if_pos hax]
      subst hax
      constructor
      · intro hy
        refine ⟨List.mem_cons_of_mem a hy, ?_⟩
        intro hya; subst hya; exact hnot hy
      · rintro ⟨hy, hne⟩
        rcases List.mem_cons.mp hy with rfl | htl
        · exact False.elim (hne rfl)
        · exact htl
    · rw [if_neg hax]
      constructor
      · intro hy
        rcases List.mem_cons.mp hy with rfl | htl
        · exact ⟨List.mem_cons_self, hax⟩
        · rcases ih.mp htl with ⟨h1, h2⟩
          exact ⟨List.mem_cons_of_mem a h1, h2⟩
      · rintro ⟨hy, hne⟩
        rcases List.mem_cons.mp hy with rfl | htl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (ih.mpr ⟨htl, hne⟩)

private theorem nodup_listErase {α : Type u} (x : α) {l : List α}
    (hnd : ListNodup l) : ListNodup (listErase x l) := by
  induction hnd with
  | nil => exact ListNodup.nil
  | @cons a tl hnot hnd' ih =>
    have : DecidableEq α := fun a b => Classical.propDecidable (a = b)
    dsimp only [listErase]
    by_cases hax : a = x
    · rw [if_pos hax]; exact hnd'
    · rw [if_neg hax]
      refine ListNodup.cons ?_ ih
      intro hmem
      exact hnot ((mem_listErase_of_nodup hnd').mp hmem).1

private def sumList {S : Type u} (A : AbGrp.{u}) (g : S → A.Carrier) : List S → A.Carrier
  | [] => A.zero
  | a :: l => A.add (g a) (sumList A g l)

private theorem sumList_add {S : Type u} (A : AbGrp.{u}) (g₁ g₂ : S → A.Carrier) (l : List S) :
    sumList A (fun s => A.add (g₁ s) (g₂ s)) l = A.add (sumList A g₁ l) (sumList A g₂ l) := by
  induction l with
  | nil => exact (A.add_zero A.zero).symm
  | cons a tl ih =>
    dsimp only [sumList]
    rw [ih, A.add_assoc, ← A.add_assoc (g₂ a), A.add_comm (g₂ a) (sumList A g₁ tl),
        A.add_assoc (sumList A g₁ tl), ← A.add_assoc]

private theorem sumList_zero {S : Type u} (A : AbGrp.{u}) (g : S → A.Carrier) (l : List S)
    (hz : ∀ s ∈ l, g s = A.zero) : sumList A g l = A.zero := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    dsimp only [sumList]
    rw [hz a List.mem_cons_self, A.zero_add]
    exact ih (fun s hs => hz s (List.mem_cons_of_mem a hs))

private theorem sumList_erase {S : Type u} (A : AbGrp.{u}) (g : S → A.Carrier)
    {x : S} {l : List S} (hmem : x ∈ l) :
    sumList A g l = A.add (g x) (sumList A g (listErase x l)) := by
  induction l with
  | nil => cases hmem
  | cons a tl ih =>
    have : DecidableEq S := fun a b => Classical.propDecidable (a = b)
    dsimp only [listErase, sumList]
    by_cases hax : a = x
    · rw [if_pos hax, hax]
    · rw [if_neg hax]
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact False.elim (hax rfl)
      · dsimp only [sumList]
        rw [ih htl, ← A.add_assoc, A.add_comm (g a) (g x), A.add_assoc]

private theorem sumList_eq_of_support {S : Type u} (A : AbGrp.{u}) (g : S → A.Carrier)
    {l₁ l₂ : List S} (hnd₁ : ListNodup l₁) (hnd₂ : ListNodup l₂)
    (h1 : ∀ s ∈ l₁, s ∉ l₂ → g s = A.zero)
    (h2 : ∀ s ∈ l₂, s ∉ l₁ → g s = A.zero) :
    sumList A g l₁ = sumList A g l₂ := by
  induction hnd₁ generalizing l₂ with
  | nil =>
    dsimp only [sumList]
    exact (sumList_zero A g l₂ (fun s hs => h2 s hs (fun h => by cases h))).symm
  | @cons a tl hnot _ ih =>
    have : DecidableEq S := fun a b => Classical.propDecidable (a = b)
    dsimp only [sumList]
    by_cases ha : a ∈ l₂
    · rw [sumList_erase A g ha]
      congr 1
      apply ih (nodup_listErase a hnd₂)
      · intro s hs hnot'
        apply h1 s (List.mem_cons_of_mem a hs)
        intro hmem2
        apply hnot'
        apply (mem_listErase_of_nodup hnd₂).mpr
        refine ⟨hmem2, ?_⟩
        intro hsa; subst hsa; exact hnot hs
      · intro s hs hnot'
        rcases (mem_listErase_of_nodup hnd₂).mp hs with ⟨hmem2, hne⟩
        apply h2 s hmem2
        intro hmem1
        rcases List.mem_cons.mp hmem1 with rfl | htl
        · exact hne rfl
        · exact hnot' htl
    · rw [h1 a List.mem_cons_self ha, A.zero_add]
      apply ih hnd₂
      · intro s hs hnot2
        exact h1 s (List.mem_cons_of_mem a hs) hnot2
      · intro s hs hnot1
        apply h2 s hs
        intro hmem1
        rcases List.mem_cons.mp hmem1 with rfl | htl
        · exact ha hs
        · exact hnot1 htl

private noncomputable def freeLiftFun {S : Type u} {A : AbGrp.{u}}
    (φ : S → A.Carrier) (f : (FreeAb S).Carrier) : A.Carrier :=
  sumList A (fun s => zsmul A (f.val s) (φ s)) (listDedup (Classical.choose f.property))

private theorem freeLiftFun_eq_sumList {S : Type u} {A : AbGrp.{u}}
    (φ : S → A.Carrier) (f : (FreeAb S).Carrier) {l : List S}
    (hnd : ListNodup l) (hcov : ∀ s, f.val s ≠ 0 → s ∈ l) :
    freeLiftFun φ f = sumList A (fun s => zsmul A (f.val s) (φ s)) l := by
  dsimp only [freeLiftFun]
  apply sumList_eq_of_support A _ (nodup_listDedup _) hnd
  · intro s _ hnot
    have h0 : f.val s = 0 :=
      Classical.byContradiction fun hne => hnot (hcov s hne)
    rw [h0]; rfl
  · intro s _ hnot
    have h0 : f.val s = 0 :=
      Classical.byContradiction fun hne =>
        hnot ((mem_listDedup s _).mpr (Classical.choose_spec f.property s hne))
    rw [h0]; rfl

private noncomputable def freeLift {S : Type u} {A : AbGrp.{u}}
    (φ : S → A.Carrier) : AbHom (FreeAb S) A where
  toFun := freeLiftFun φ
  map_add f g := by
    rcases f.property with ⟨lf, hlf⟩
    rcases g.property with ⟨lg, hlg⟩
    let l := listDedup (lf ++ lg)
    have hnd : ListNodup l := nodup_listDedup _
    have hcf : ∀ s, f.val s ≠ 0 → s ∈ l := fun s hs =>
      (mem_listDedup s _).mpr (List.mem_append_left lg (hlf s hs))
    have hcg : ∀ s, g.val s ≠ 0 → s ∈ l := fun s hs =>
      (mem_listDedup s _).mpr (List.mem_append_right lf (hlg s hs))
    have hcfg : ∀ s, ((FreeAb S).add f g).val s ≠ 0 → s ∈ l := fun s hs => by
      by_cases hf : f.val s = 0
      · apply hcg s; intro hg; apply hs; change f.val s + g.val s = 0; rw [hf, hg]; rfl
      · exact hcf s hf
    rw [freeLiftFun_eq_sumList φ ((FreeAb S).add f g) hnd hcfg,
        freeLiftFun_eq_sumList φ f hnd hcf,
        freeLiftFun_eq_sumList φ g hnd hcg,
        ← sumList_add]
    congr 1
    funext s
    exact zsmul_add_left A (f.val s) (g.val s) (φ s)

private theorem freeLift_single {S : Type u} {A : AbGrp.{u}}
    (φ : S → A.Carrier) (s : S) :
    (freeLift φ).toFun (freeSingle s) = φ s := by
  have : DecidableEq S := fun a b => Classical.propDecidable (a = b)
  have hnd : ListNodup [s] := ListNodup.cons (fun h => by cases h) ListNodup.nil
  have hcov : ∀ t, (freeSingle s).val t ≠ 0 → t ∈ [s] := fun t ht => by
    by_cases hts : t = s
    · subst hts; exact List.mem_cons_self
    · exfalso; apply ht; dsimp only [freeSingle]; rw [if_neg hts]
  dsimp only [freeLift]
  rw [freeLiftFun_eq_sumList φ (freeSingle s) hnd hcov]
  dsimp only [sumList, freeSingle]
  rw [if_pos rfl, zsmul_one_left, A.add_zero]

private theorem freeLift_unique {S : Type u} {A : AbGrp.{u}}
    (h₁ h₂ : AbHom (FreeAb S) A)
    (heq : ∀ s, h₁.toFun (freeSingle s) = h₂.toFun (freeSingle s)) :
    h₁ = h₂ := by
  apply AbHom.ext
  intro f
  have hrep : ∀ (l : List S), ListNodup l → ∀ (g : (FreeAb S).Carrier),
      (∀ s, g.val s ≠ 0 → s ∈ l) → h₁.toFun g = h₂.toFun g := by
    intro l hnd
    induction hnd with
    | nil =>
      intro g hcov
      have hg : g = (FreeAb S).zero := by
        apply Subtype.ext; funext s
        exact Classical.byContradiction fun hne => by cases hcov s hne
      rw [hg, h₁.map_zero, h₂.map_zero]
    | @cons a tl _ _ ih =>
      intro g hcov
      have : DecidableEq S := fun a b => Classical.propDecidable (a = b)
      let r : (FreeAb S).Carrier :=
        ⟨fun s => if s = a then 0 else g.val s,
         ⟨tl, fun s hs => by
           by_cases hsa : s = a
           · exfalso; apply hs; dsimp only; rw [if_pos hsa]
           · dsimp only at hs; rw [if_neg hsa] at hs
             rcases List.mem_cons.mp (hcov s hs) with rfl | htl
             · exact False.elim (hsa rfl)
             · exact htl⟩⟩
      have hdecomp : g = (FreeAb S).add (zsmul (FreeAb S) (g.val a) (freeSingle a)) r := by
        apply Subtype.ext; funext s
        have hz : ∀ (k : Int), (zsmul (FreeAb S) k (freeSingle a)).val s =
            if s = a then k else 0 := by
          intro k
          cases k with
          | ofNat n =>
            rw [zsmul, freeAb_nsmul_val]
            dsimp only [freeSingle]
            by_cases hsa : s = a
            · rw [if_pos hsa, if_pos hsa, Int.mul_one]; rfl
            · rw [if_neg hsa, if_neg hsa, Int.mul_zero]
          | negSucc n =>
            change -(nsmul (n + 1) (freeSingle a)).val s = if s = a then Int.negSucc n else 0
            rw [freeAb_nsmul_val]
            dsimp only [freeSingle]
            by_cases hsa : s = a
            · rw [if_pos hsa, if_pos hsa, Int.mul_one]; rfl
            · rw [if_neg hsa, if_neg hsa, Int.mul_zero]; rfl
        change g.val s = (zsmul (FreeAb S) (g.val a) (freeSingle a)).val s + r.val s
        rw [hz]
        dsimp only [r]
        by_cases hsa : s = a
        · subst hsa; rw [if_pos rfl, if_pos rfl, Int.add_zero]
        · rw [if_neg hsa, if_neg hsa, Int.zero_add]
      have hzmap : ∀ (m : AbHom (FreeAb S) A) (k : Int) (x : (FreeAb S).Carrier),
          m.toFun (zsmul (FreeAb S) k x) = zsmul A k (m.toFun x) := by
        intro m k x
        cases k with
        | ofNat n => exact m.map_nsmul n x
        | negSucc n =>
          change m.toFun ((FreeAb S).neg (nsmul (n + 1) x)) = A.neg (nsmul (n + 1) (m.toFun x))
          rw [m.map_neg, m.map_nsmul]
      rw [hdecomp, h₁.map_add, h₂.map_add, hzmap, hzmap, heq a]
      congr 1
      apply ih r
      intro s hs
      by_cases hsa : s = a
      · exfalso; apply hs; dsimp only [r]; rw [if_pos hsa]
      · dsimp only [r] at hs; rw [if_neg hsa] at hs
        rcases List.mem_cons.mp (hcov s hs) with rfl | htl
        · exact False.elim (hsa rfl)
        · exact htl
  rcases f.property with ⟨l, hl⟩
  exact hrep (listDedup l) (nodup_listDedup l) f (fun s hs => (mem_listDedup s l).mpr (hl s hs))

private theorem isProjective_freeAb (S : Type u) : IsProjective (FreeAb S) := by
  intro A B p hp f
  let φ : S → A.Carrier := fun s => Classical.choose (hp (f.toFun (freeSingle s)))
  refine ⟨freeLift φ, ?_⟩
  have hcomp : AbHom.comp p (freeLift φ) = f := by
    apply freeLift_unique
    intro s
    dsimp only [AbHom.comp]
    rw [freeLift_single]
    exact Classical.choose_spec (hp (f.toFun (freeSingle s)))
  intro x
  exact congrArg (fun g => g.toFun x) hcomp

private noncomputable def freeAug (X : AbGrp.{u}) : AbHom (FreeAb X.Carrier) X :=
  freeLift (fun x => x)

private theorem freeAug_surj (X : AbGrp.{u}) : IsSurjective (freeAug X) := by
  intro x
  exact ⟨freeSingle x, freeLift_single (fun y => y) x⟩

end FreeAbelianGroup

section HomologicalAlgebra

/-- A non-negatively graded chain complex of abelian groups. -/
private structure ChainComplex where
  obj : Nat → AbGrp.{u}
  d : (n : Nat) → AbHom (obj (n + 1)) (obj n)
  d_sq : ∀ n x, (d n).toFun ((d (n + 1)).toFun x) = (obj n).zero

private def IsCycle (C : ChainComplex.{u}) : (k : Nat) → (C.obj k).Carrier → Prop
  | 0, _ => True
  | k + 1, x => (C.d k).toFun x = (C.obj k).zero

private def CycleGrp (C : ChainComplex.{u}) (k : Nat) : AbGrp.{u} where
  Carrier := { x : (C.obj k).Carrier // IsCycle C k x }
  zero := ⟨(C.obj k).zero, by
    cases k with
    | zero => trivial
    | succ m => exact (C.d m).map_zero⟩
  add x y := ⟨(C.obj k).add x.val y.val, by
    cases k with
    | zero => trivial
    | succ m =>
      change (C.d m).toFun ((C.obj (m + 1)).add x.val y.val) = (C.obj m).zero
      rw [(C.d m).map_add, x.property, y.property, (C.obj m).add_zero]⟩
  neg x := ⟨(C.obj k).neg x.val, by
    cases k with
    | zero => trivial
    | succ m =>
      change (C.d m).toFun ((C.obj (m + 1)).neg x.val) = (C.obj m).zero
      rw [(C.d m).map_neg, x.property, (C.obj m).neg_zero]⟩
  add_assoc x y z := Subtype.ext ((C.obj k).add_assoc x.val y.val z.val)
  zero_add x := Subtype.ext ((C.obj k).zero_add x.val)
  add_zero x := Subtype.ext ((C.obj k).add_zero x.val)
  add_comm x y := Subtype.ext ((C.obj k).add_comm x.val y.val)
  add_left_neg x := Subtype.ext ((C.obj k).add_left_neg x.val)

private def HomRel (C : ChainComplex.{u}) (k : Nat) (x y : (CycleGrp C k).Carrier) : Prop :=
  ∃ z : (C.obj (k + 1)).Carrier,
    (C.obj k).add x.val ((C.obj k).neg y.val) = (C.d k).toFun z

private theorem homRel_refl (C : ChainComplex.{u}) (k : Nat) (x : (CycleGrp C k).Carrier) :
    HomRel C k x x :=
  ⟨(C.obj (k + 1)).zero, by rw [(C.obj k).add_right_neg, (C.d k).map_zero]⟩

private theorem homRel_symm (C : ChainComplex.{u}) (k : Nat) {x y : (CycleGrp C k).Carrier}
    (h : HomRel C k x y) : HomRel C k y x := by
  rcases h with ⟨z, hz⟩
  refine ⟨(C.obj (k + 1)).neg z, ?_⟩
  rw [(C.d k).map_neg, ← hz, (C.obj k).neg_add, (C.obj k).neg_neg, (C.obj k).add_comm]

private theorem homRel_trans (C : ChainComplex.{u}) (k : Nat) {x y z : (CycleGrp C k).Carrier}
    (h1 : HomRel C k x y) (h2 : HomRel C k y z) : HomRel C k x z := by
  rcases h1 with ⟨w1, hw1⟩
  rcases h2 with ⟨w2, hw2⟩
  refine ⟨(C.obj (k + 1)).add w1 w2, ?_⟩
  rw [(C.d k).map_add, ← hw1, ← hw2]
  rw [(C.obj k).add_assoc, ← (C.obj k).add_assoc ((C.obj k).neg y.val),
      (C.obj k).add_left_neg, (C.obj k).zero_add]

private theorem quot_eq_iff_homRel (C : ChainComplex.{u}) (k : Nat)
    (x y : (CycleGrp C k).Carrier) :
    Quot.mk (HomRel C k) x = Quot.mk (HomRel C k) y ↔ HomRel C k x y := by
  constructor
  · intro h
    have hx : Quot.lift (fun z => HomRel C k x z)
        (fun _ _ hab => propext ⟨fun hxa => homRel_trans C k hxa hab,
                                 fun hxb => homRel_trans C k hxb (homRel_symm C k hab)⟩)
        (Quot.mk (HomRel C k) x) := homRel_refl C k x
    rw [h] at hx
    exact hx
  · exact Quot.sound

private def Homology (C : ChainComplex.{u}) (k : Nat) : AbGrp.{u} where
  Carrier := Quot (HomRel C k)
  zero := Quot.mk _ (CycleGrp C k).zero
  add :=
    Quot.lift
      (fun x =>
        Quot.lift
          (fun y => Quot.mk (HomRel C k) ((CycleGrp C k).add x y))
          (fun y₁ y₂ ⟨z, hz⟩ => Quot.sound ⟨z, by
            change (C.obj k).add ((C.obj k).add x.val y₁.val)
              ((C.obj k).neg ((C.obj k).add x.val y₂.val)) = (C.d k).toFun z
            rw [(C.obj k).neg_add, (C.obj k).add_assoc, ← (C.obj k).add_assoc y₁.val,
                (C.obj k).add_comm y₁.val ((C.obj k).neg x.val),
                (C.obj k).add_assoc ((C.obj k).neg x.val),
                ← (C.obj k).add_assoc x.val ((C.obj k).neg x.val),
                (C.obj k).add_right_neg, (C.obj k).zero_add]
            exact hz⟩))
      (fun x₁ x₂ ⟨z, hz⟩ => by
        funext qy
        induction qy using Quot.ind with | _ y =>
        exact Quot.sound ⟨z, by
          change (C.obj k).add ((C.obj k).add x₁.val y.val)
            ((C.obj k).neg ((C.obj k).add x₂.val y.val)) = (C.d k).toFun z
          rw [(C.obj k).neg_add, (C.obj k).add_assoc, ← (C.obj k).add_assoc y.val,
              (C.obj k).add_comm y.val ((C.obj k).neg x₂.val),
              (C.obj k).add_assoc ((C.obj k).neg x₂.val),
              (C.obj k).add_right_neg, (C.obj k).add_zero]
          exact hz⟩)
  neg := Quot.lift
    (fun x => Quot.mk _ ((CycleGrp C k).neg x))
    (fun x y ⟨z, hz⟩ => Quot.sound ⟨(C.obj (k + 1)).neg z, by
      change (C.obj k).add ((C.obj k).neg x.val) ((C.obj k).neg ((C.obj k).neg y.val)) =
        (C.d k).toFun ((C.obj (k + 1)).neg z)
      rw [(C.d k).map_neg, ← hz, (C.obj k).neg_add, (C.obj k).neg_neg]⟩)
  add_assoc x y z := by
    induction x using Quot.ind with | _ x =>
    induction y using Quot.ind with | _ y =>
    induction z using Quot.ind with | _ z =>
    exact congrArg (Quot.mk _) ((CycleGrp C k).add_assoc x y z)
  zero_add x := by
    induction x using Quot.ind with | _ x =>
    exact congrArg (Quot.mk _) ((CycleGrp C k).zero_add x)
  add_zero x := by
    induction x using Quot.ind with | _ x =>
    exact congrArg (Quot.mk _) ((CycleGrp C k).add_zero x)
  add_comm x y := by
    induction x using Quot.ind with | _ x =>
    induction y using Quot.ind with | _ y =>
    exact congrArg (Quot.mk _) ((CycleGrp C k).add_comm x y)
  add_left_neg x := by
    induction x using Quot.ind with | _ x =>
    exact congrArg (Quot.mk _) ((CycleGrp C k).add_left_neg x)

private structure ChainMap (C D : ChainComplex.{u}) where
  f : (n : Nat) → AbHom (C.obj n) (D.obj n)
  comm : ∀ n x, (D.d n).toFun ((f (n + 1)).toFun x) = (f n).toFun ((C.d n).toFun x)

private def ChainMap.id (C : ChainComplex.{u}) : ChainMap C C where
  f n := AbHom.id (C.obj n)
  comm _ _ := rfl

private def ChainMap.comp {C D E : ChainComplex.{u}} (ψ : ChainMap D E) (φ : ChainMap C D) :
    ChainMap C E where
  f n := AbHom.comp (ψ.f n) (φ.f n)
  comm n x := by dsimp only [AbHom.comp]; rw [ψ.comm, φ.comm]

private def ChainMap.add {C D : ChainComplex.{u}} (φ ψ : ChainMap C D) : ChainMap C D where
  f n := AbHom.add (φ.f n) (ψ.f n)
  comm n x := by
    dsimp only [AbHom.add]
    rw [(D.d n).map_add, φ.comm, ψ.comm]

private def ChainMap.toCycle {C D : ChainComplex.{u}} (φ : ChainMap C D) (k : Nat)
    (x : (CycleGrp C k).Carrier) : (CycleGrp D k).Carrier :=
  ⟨(φ.f k).toFun x.val, by
    cases k with
    | zero => trivial
    | succ m =>
      change (D.d m).toFun ((φ.f (m + 1)).toFun x.val) = (D.obj m).zero
      rw [φ.comm, x.property, (φ.f m).map_zero]⟩

private def ChainMap.homologyMap {C D : ChainComplex.{u}} (φ : ChainMap C D) (k : Nat) :
    AbHom (Homology C k) (Homology D k) where
  toFun := Quot.lift
    (fun x => Quot.mk (HomRel D k) (φ.toCycle k x))
    (fun x y ⟨z, hz⟩ => Quot.sound ⟨(φ.f (k + 1)).toFun z, by
      change (D.obj k).add ((φ.f k).toFun x.val) ((D.obj k).neg ((φ.f k).toFun y.val)) =
        (D.d k).toFun ((φ.f (k + 1)).toFun z)
      rw [φ.comm, ← (φ.f k).map_sub, hz]⟩)
  map_add qx qy := by
    induction qx using Quot.ind with | _ x =>
    induction qy using Quot.ind with | _ y =>
    apply congrArg (Quot.mk _)
    exact Subtype.ext ((φ.f k).map_add x.val y.val)

private theorem ChainMap.homologyMap_id (C : ChainComplex.{u}) (k : Nat) :
    (ChainMap.id C).homologyMap k = AbHom.id (Homology C k) := by
  apply AbHom.ext; intro qx
  induction qx using Quot.ind with | _ x =>
  rfl

private theorem ChainMap.homologyMap_comp {C D E : ChainComplex.{u}}
    (ψ : ChainMap D E) (φ : ChainMap C D) (k : Nat) :
    (ChainMap.comp ψ φ).homologyMap k = AbHom.comp (ψ.homologyMap k) (φ.homologyMap k) := by
  apply AbHom.ext; intro qx
  induction qx using Quot.ind with | _ x =>
  rfl

private theorem ChainMap.homologyMap_add {C D : ChainComplex.{u}}
    (φ ψ : ChainMap C D) (k : Nat) :
    (ChainMap.add φ ψ).homologyMap k = AbHom.add (φ.homologyMap k) (ψ.homologyMap k) := by
  apply AbHom.ext; intro qx
  induction qx using Quot.ind with | _ x =>
  rfl

private structure ChainHomotopy {C D : ChainComplex.{u}} (φ ψ : ChainMap C D) where
  s : (n : Nat) → AbHom (C.obj n) (D.obj (n + 1))
  h0 : ∀ x, (D.obj 0).add ((φ.f 0).toFun x) ((D.obj 0).neg ((ψ.f 0).toFun x)) =
    (D.d 0).toFun ((s 0).toFun x)
  hsucc : ∀ n x, (D.obj (n + 1)).add ((φ.f (n + 1)).toFun x) ((D.obj (n + 1)).neg ((ψ.f (n + 1)).toFun x)) =
    (D.obj (n + 1)).add ((D.d (n + 1)).toFun ((s (n + 1)).toFun x)) ((s n).toFun ((C.d n).toFun x))

private theorem ChainHomotopy.homologyMap_eq {C D : ChainComplex.{u}} {φ ψ : ChainMap C D}
    (ht : ChainHomotopy φ ψ) (k : Nat) :
    φ.homologyMap k = ψ.homologyMap k := by
  apply AbHom.ext; intro qx
  induction qx using Quot.ind with | _ x =>
  apply Quot.sound
  cases k with
  | zero => exact ⟨(ht.s 0).toFun x.val, ht.h0 x.val⟩
  | succ m =>
    refine ⟨(ht.s (m + 1)).toFun x.val, ?_⟩
    have h := ht.hsucc m x.val
    rw [x.property, (ht.s m).map_zero, (D.obj (m + 1)).add_zero] at h
    exact h

private def AddFunctor.mapComplex (F : AddFunctor.{u}) (C : ChainComplex.{u}) :
    ChainComplex.{u} where
  obj n := F.obj (C.obj n)
  d n := F.map (C.d n)
  d_sq n x := by
    have hcomp : AbHom.comp (C.d n) (C.d (n + 1)) = AbHom.zero (C.obj (n + 2)) (C.obj n) := by
      apply AbHom.ext; intro y; exact C.d_sq n y
    have h := congrArg F.map hcomp
    rw [F.map_comp, F.map_zero_hom] at h
    exact congrArg (fun g => g.toFun x) h

private def AddFunctor.mapChainMap (F : AddFunctor.{u}) {C D : ChainComplex.{u}}
    (φ : ChainMap C D) : ChainMap (F.mapComplex C) (F.mapComplex D) where
  f n := F.map (φ.f n)
  comm n x := by
    have hcomp : AbHom.comp (D.d n) (φ.f (n + 1)) = AbHom.comp (φ.f n) (C.d n) := by
      apply AbHom.ext; intro y; exact φ.comm n y
    have h := congrArg F.map hcomp
    rw [F.map_comp, F.map_comp] at h
    exact congrArg (fun g => g.toFun x) h

private def AddFunctor.mapChainHomotopy (F : AddFunctor.{u}) {C D : ChainComplex.{u}}
    {φ ψ : ChainMap C D} (ht : ChainHomotopy φ ψ) :
    ChainHomotopy (F.mapChainMap φ) (F.mapChainMap ψ) where
  s n := F.map (ht.s n)
  h0 x := by
    have heq : AbHom.sub (φ.f 0) (ψ.f 0) = AbHom.comp (D.d 0) (ht.s 0) := by
      apply AbHom.ext; intro y; exact ht.h0 y
    have h := congrArg F.map heq
    rw [F.map_sub_hom, F.map_comp] at h
    exact congrArg (fun g => g.toFun x) h
  hsucc n x := by
    have heq : AbHom.sub (φ.f (n + 1)) (ψ.f (n + 1)) =
        AbHom.add (AbHom.comp (D.d (n + 1)) (ht.s (n + 1))) (AbHom.comp (ht.s n) (C.d n)) := by
      apply AbHom.ext; intro y; exact ht.hsucc n y
    have h := congrArg F.map heq
    rw [F.map_sub_hom, F.map_add, F.map_comp, F.map_comp] at h
    exact congrArg (fun g => g.toFun x) h

private theorem AddFunctor.mapChainMap_id (F : AddFunctor.{u}) (C : ChainComplex.{u}) :
    F.mapChainMap (ChainMap.id C) = ChainMap.id (F.mapComplex C) := by
  dsimp only [AddFunctor.mapChainMap, ChainMap.id, AddFunctor.mapComplex]
  congr
  funext n
  exact F.map_id (C.obj n)

private theorem AddFunctor.mapChainMap_comp (F : AddFunctor.{u}) {C D E : ChainComplex.{u}}
    (ψ : ChainMap D E) (φ : ChainMap C D) :
    F.mapChainMap (ChainMap.comp ψ φ) = ChainMap.comp (F.mapChainMap ψ) (F.mapChainMap φ) := by
  dsimp only [AddFunctor.mapChainMap, ChainMap.comp]
  congr
  funext n
  exact F.map_comp (ψ.f n) (φ.f n)

private theorem AddFunctor.mapChainMap_add (F : AddFunctor.{u}) {C D : ChainComplex.{u}}
    (φ ψ : ChainMap C D) :
    F.mapChainMap (ChainMap.add φ ψ) = ChainMap.add (F.mapChainMap φ) (F.mapChainMap ψ) := by
  dsimp only [AddFunctor.mapChainMap, ChainMap.add]
  congr
  funext n
  exact F.map_add (φ.f n) (ψ.f n)

/-- A projective resolution of an abelian group `X`. -/
private structure ProjRes (X : AbGrp.{u}) where
  complex : ChainComplex.{u}
  aug : AbHom (complex.obj 0) X
  proj : ∀ n, IsProjective (complex.obj n)
  aug_surj : IsSurjective aug
  exact0 : IsExactAt (complex.d 0) aug
  exact_succ : ∀ n, IsExactAt (complex.d (n + 1)) (complex.d n)

/-- Recursive step building the canonical free resolution of `X`. -/
private noncomputable def canonStep (X : AbGrp.{u}) :
    Nat → Σ P : AbGrp.{u}, Σ K : AbGrp.{u}, AbHom K P
  | 0 => ⟨FreeAb X.Carrier, KernelGrp (freeAug X), kerIncl (freeAug X)⟩
  | n + 1 =>
    let s := canonStep X n
    let P' := FreeAb s.2.1.Carrier
    let dn : AbHom P' s.1 := AbHom.comp s.2.2 (freeAug s.2.1)
    ⟨P', KernelGrp dn, kerIncl dn⟩

private theorem canonStep_obj_eq (X : AbGrp.{u}) (n : Nat) :
    ∃ S : Type u, (canonStep X n).1 = FreeAb S := by
  cases n with
  | zero => exact ⟨X.Carrier, rfl⟩
  | succ m => exact ⟨(canonStep X m).2.1.Carrier, rfl⟩

private noncomputable def canonRes (X : AbGrp.{u}) : ProjRes X where
  complex :=
    { obj := fun n => (canonStep X n).1
      d := fun n => AbHom.comp (canonStep X n).2.2 (freeAug (canonStep X n).2.1)
      d_sq := fun n x => by
        dsimp only [AbHom.comp]
        exact ((freeAug (canonStep X (n + 1)).2.1).toFun x).property }
  aug := freeAug X
  proj n := by
    cases n with
    | zero => exact isProjective_freeAb X.Carrier
    | succ m => exact isProjective_freeAb (canonStep X m).2.1.Carrier
  aug_surj := freeAug_surj X
  exact0 := by
    constructor
    · intro a
      dsimp only [AbHom.comp]
      exact ((freeAug (KernelGrp (freeAug X))).toFun a).property
    · intro b hb
      let kb : (KernelGrp (freeAug X)).Carrier := ⟨b, hb⟩
      exact ⟨freeSingle kb, congrArg Subtype.val (freeLift_single (fun y => y) kb)⟩
  exact_succ n := by
    constructor
    · intro a
      dsimp only [AbHom.comp]
      exact ((freeAug (canonStep X (n + 1)).2.1).toFun a).property
    · intro b hb
      let kb : (canonStep X (n + 1)).2.1.Carrier := ⟨b, hb⟩
      exact ⟨freeSingle kb, congrArg Subtype.val (freeLift_single (fun y => y) kb)⟩

private theorem lift_along_exact {P A B C : AbGrp.{u}}
    (hP : IsProjective P) (d : AbHom A B) (e : AbHom B C)
    (hex : IsExactAt d e) (g : AbHom P B) (h0 : ∀ x, e.toFun (g.toFun x) = C.zero) :
    ∃ l : AbHom P A, ∀ x, d.toFun (l.toFun x) = g.toFun x := by
  let d' : AbHom A (KernelGrp e) :=
    { toFun := fun a => ⟨d.toFun a, hex.1 a⟩
      map_add := fun a₁ a₂ => Subtype.ext (d.map_add a₁ a₂) }
  have hd'_surj : IsSurjective d' := by
    intro y
    rcases hex.2 y.val y.property with ⟨a, ha⟩
    exact ⟨a, Subtype.ext ha⟩
  let g' : AbHom P (KernelGrp e) :=
    { toFun := fun x => ⟨g.toFun x, h0 x⟩
      map_add := fun x₁ x₂ => Subtype.ext (g.map_add x₁ x₂) }
  rcases hP d' hd'_surj g' with ⟨l, hl⟩
  exact ⟨l, fun x => congrArg Subtype.val (hl x)⟩

/-- Comparison Theorem (Existence): every homomorphism lifts to a chain map between
    projective resolutions. -/
private noncomputable def liftMapBase {X Y : AbGrp.{u}}
    (P : ProjRes X) (Q : ProjRes Y) (f : AbHom X Y) :
    { φ : AbHom (P.complex.obj 0) (Q.complex.obj 0) //
      ∀ x, Q.aug.toFun (φ.toFun x) = f.toFun (P.aug.toFun x) } :=
  let ex := P.proj 0 Q.aug Q.aug_surj (AbHom.comp f P.aug)
  ⟨Classical.choose ex, Classical.choose_spec ex⟩

private noncomputable def liftMapRec {X Y : AbGrp.{u}}
    (P : ProjRes X) (Q : ProjRes Y) (f : AbHom X Y) :
    (n : Nat) →
      (φ : AbHom (P.complex.obj n) (Q.complex.obj n)) ×
      (φ_prev : match n with | 0 => PUnit.{u + 1} | m + 1 => AbHom (P.complex.obj m) (Q.complex.obj m)) ×
      PLift (match n with
       | 0 => ∀ x, Q.aug.toFun (φ.toFun x) = f.toFun (P.aug.toFun x)
       | m + 1 => ∀ x, (Q.complex.d m).toFun (φ.toFun x) = φ_prev.toFun ((P.complex.d m).toFun x))
  | 0 =>
    let b := liftMapBase P Q f
    ⟨b.val, PUnit.unit, ⟨b.property⟩⟩
  | 1 =>
    let prev := liftMapRec P Q f 0
    let ex := lift_along_exact (P.proj 1) (Q.complex.d 0) Q.aug Q.exact0
      (AbHom.comp prev.1 (P.complex.d 0))
      (fun x => by
        dsimp only [AbHom.comp]
        rw [prev.2.2.down, P.exact0.1, f.map_zero])
    ⟨Classical.choose ex, prev.1, ⟨Classical.choose_spec ex⟩⟩
  | m + 2 =>
    let prev := liftMapRec P Q f (m + 1)
    let ex := lift_along_exact (P.proj (m + 2)) (Q.complex.d (m + 1)) (Q.complex.d m)
      (Q.exact_succ m) (AbHom.comp prev.1 (P.complex.d (m + 1)))
      (fun x => by
        dsimp only [AbHom.comp]
        rw [prev.2.2.down, P.complex.d_sq, prev.2.1.map_zero])
    ⟨Classical.choose ex, prev.1, ⟨Classical.choose_spec ex⟩⟩

private theorem liftMapRec_prev {X Y : AbGrp.{u}}
    (P : ProjRes X) (Q : ProjRes Y) (f : AbHom X Y) (n : Nat) :
    (liftMapRec P Q f (n + 1)).2.1 = (liftMapRec P Q f n).1 := by
  cases n <;> rfl

private noncomputable def liftChainMap {X Y : AbGrp.{u}}
    (P : ProjRes X) (Q : ProjRes Y) (f : AbHom X Y) :
    ChainMap P.complex Q.complex where
  f n := (liftMapRec P Q f n).1
  comm n x := by
    have h := (liftMapRec P Q f (n + 1)).2.2.down x
    rw [liftMapRec_prev P Q f n] at h
    exact h

private theorem liftChainMap_aug {X Y : AbGrp.{u}}
    (P : ProjRes X) (Q : ProjRes Y) (f : AbHom X Y) (x : (P.complex.obj 0).Carrier) :
    Q.aug.toFun ((liftChainMap P Q f).f 0 |>.toFun x) = f.toFun (P.aug.toFun x) :=
  (liftMapRec P Q f 0).2.2.down x

/-- Comparison Theorem (Uniqueness up to chain homotopy). -/
private noncomputable def liftHomRec {X Y : AbGrp.{u}}
    (P : ProjRes X) (Q : ProjRes Y) (φ ψ : ChainMap P.complex Q.complex)
    (haug : ∀ x, Q.aug.toFun ((φ.f 0).toFun x) = Q.aug.toFun ((ψ.f 0).toFun x)) :
    (n : Nat) →
      (s : AbHom (P.complex.obj n) (Q.complex.obj (n + 1))) ×
      (s_prev : match n with | 0 => PUnit.{u + 1} | m + 1 => AbHom (P.complex.obj m) (Q.complex.obj (m + 1))) ×
      PLift (match n with
        | 0 => ∀ x, (Q.complex.d 0).toFun (s.toFun x) =
            (Q.complex.obj 0).add ((φ.f 0).toFun x) ((Q.complex.obj 0).neg ((ψ.f 0).toFun x))
        | m + 1 => ∀ x, (Q.complex.d (m + 1)).toFun (s.toFun x) =
            (Q.complex.obj (m + 1)).add
              ((Q.complex.obj (m + 1)).add ((φ.f (m + 1)).toFun x)
                ((Q.complex.obj (m + 1)).neg ((ψ.f (m + 1)).toFun x)))
              ((Q.complex.obj (m + 1)).neg (s_prev.toFun ((P.complex.d m).toFun x))))
  | 0 =>
    let ex := lift_along_exact (P.proj 0) (Q.complex.d 0) Q.aug Q.exact0
      (AbHom.sub (φ.f 0) (ψ.f 0))
      (fun x => by
        dsimp only [AbHom.sub, AbHom.add, AbHom.neg]
        rw [Q.aug.map_add, Q.aug.map_neg, haug x, Y.add_right_neg])
    ⟨Classical.choose ex, PUnit.unit, ⟨Classical.choose_spec ex⟩⟩
  | 1 =>
    let prev := liftHomRec P Q φ ψ haug 0
    let target : AbHom (P.complex.obj 1) (Q.complex.obj 1) :=
      AbHom.sub (AbHom.sub (φ.f 1) (ψ.f 1)) (AbHom.comp prev.1 (P.complex.d 0))
    let ex := lift_along_exact (P.proj 1) (Q.complex.d 1) (Q.complex.d 0)
      (Q.exact_succ 0) target
      (fun x => by
        dsimp only [target, AbHom.sub, AbHom.add, AbHom.neg, AbHom.comp]
        rw [(Q.complex.d 0).map_add, (Q.complex.d 0).map_add,
            (Q.complex.d 0).map_neg, (Q.complex.d 0).map_neg,
            φ.comm 0 x, ψ.comm 0 x, prev.2.2.down ((P.complex.d 0).toFun x),
            (Q.complex.obj 0).add_right_neg])
    ⟨Classical.choose ex, prev.1, ⟨Classical.choose_spec ex⟩⟩
  | m + 2 =>
    let prev := liftHomRec P Q φ ψ haug (m + 1)
    let target : AbHom (P.complex.obj (m + 2)) (Q.complex.obj (m + 2)) :=
      AbHom.sub (AbHom.sub (φ.f (m + 2)) (ψ.f (m + 2))) (AbHom.comp prev.1 (P.complex.d (m + 1)))
    let ex := lift_along_exact (P.proj (m + 2)) (Q.complex.d (m + 2)) (Q.complex.d (m + 1))
      (Q.exact_succ (m + 1)) target
      (fun x => by
        dsimp only [target, AbHom.sub, AbHom.add, AbHom.neg, AbHom.comp]
        rw [(Q.complex.d (m + 1)).map_add, (Q.complex.d (m + 1)).map_add,
            (Q.complex.d (m + 1)).map_neg, (Q.complex.d (m + 1)).map_neg,
            φ.comm (m + 1) x, ψ.comm (m + 1) x,
            prev.2.2.down ((P.complex.d (m + 1)).toFun x),
            P.complex.d_sq m x, prev.2.1.map_zero, (Q.complex.obj (m + 1)).neg_zero,
            (Q.complex.obj (m + 1)).add_zero,
            (Q.complex.obj (m + 1)).add_right_neg])
    ⟨Classical.choose ex, prev.1, ⟨Classical.choose_spec ex⟩⟩

private theorem liftHomRec_prev {X Y : AbGrp.{u}}
    (P : ProjRes X) (Q : ProjRes Y) (φ ψ : ChainMap P.complex Q.complex)
    (haug : ∀ x, Q.aug.toFun ((φ.f 0).toFun x) = Q.aug.toFun ((ψ.f 0).toFun x)) (n : Nat) :
    (liftHomRec P Q φ ψ haug (n + 1)).2.1 = (liftHomRec P Q φ ψ haug n).1 := by
  cases n <;> rfl

private noncomputable def liftChainHomotopy {X Y : AbGrp.{u}}
    (P : ProjRes X) (Q : ProjRes Y) (φ ψ : ChainMap P.complex Q.complex)
    (haug : ∀ x, Q.aug.toFun ((φ.f 0).toFun x) = Q.aug.toFun ((ψ.f 0).toFun x)) :
    ChainHomotopy φ ψ where
  s n := (liftHomRec P Q φ ψ haug n).1
  h0 x := ((liftHomRec P Q φ ψ haug 0).2.2.down x).symm
  hsucc n x := by
    have hstep := (liftHomRec P Q φ ψ haug (n + 1)).2.2.down x
    rw [liftHomRec_prev P Q φ ψ haug n] at hstep
    have h2 := congrArg
      (fun z => (Q.complex.obj (n + 1)).add z
        ((liftHomRec P Q φ ψ haug n).1.toFun ((P.complex.d n).toFun x))) hstep
    rw [(Q.complex.obj (n + 1)).add_assoc, (Q.complex.obj (n + 1)).add_left_neg,
        (Q.complex.obj (n + 1)).add_zero] at h2
    exact h2.symm

/-- Canonical isomorphism on homology between any two projective resolutions of `X`. -/
private noncomputable def projResHomologyIso (F : AddFunctor.{u}) {X : AbGrp.{u}}
    (P Q : ProjRes X) (k : Nat) :
    AbIso (Homology (F.mapComplex P.complex) k) (Homology (F.mapComplex Q.complex) k) :=
  let φ := liftChainMap P Q (AbHom.id X)
  let ψ := liftChainMap Q P (AbHom.id X)
  { toHom := (F.mapChainMap φ).homologyMap k
    invHom := (F.mapChainMap ψ).homologyMap k
    left_inv := fun q => by
      have ht : ChainHomotopy (ChainMap.comp ψ φ) (ChainMap.id P.complex) :=
        liftChainHomotopy P P (ChainMap.comp ψ φ) (ChainMap.id P.complex) (fun x => by
          dsimp only [ChainMap.comp, ChainMap.id, AbHom.comp, AbHom.id]
          rw [liftChainMap_aug Q P, liftChainMap_aug P Q]; rfl)
      have h := (F.mapChainHomotopy ht).homologyMap_eq k
      rw [F.mapChainMap_comp, F.mapChainMap_id, ChainMap.homologyMap_comp,
          ChainMap.homologyMap_id] at h
      exact congrArg (fun g => g.toFun q) h
    right_inv := fun q => by
      have ht : ChainHomotopy (ChainMap.comp φ ψ) (ChainMap.id Q.complex) :=
        liftChainHomotopy Q Q (ChainMap.comp φ ψ) (ChainMap.id Q.complex) (fun x => by
          dsimp only [ChainMap.comp, ChainMap.id, AbHom.comp, AbHom.id]
          rw [liftChainMap_aug P Q, liftChainMap_aug Q P]; rfl)
      have h := (F.mapChainHomotopy ht).homologyMap_eq k
      rw [F.mapChainMap_comp, F.mapChainMap_id, ChainMap.homologyMap_comp,
          ChainMap.homologyMap_id] at h
      exact congrArg (fun g => g.toFun q) h }

end HomologicalAlgebra

section DerivedFunctors

/-- The `k`-th left derived functor `L_k F` computed via canonical free resolutions. -/
private noncomputable def leftDerived (F : AddFunctor.{u}) (k : Nat) : AddFunctor.{u} where
  obj X := Homology (F.mapComplex (canonRes X).complex) k
  map {X Y} f := (F.mapChainMap (liftChainMap (canonRes X) (canonRes Y) f)).homologyMap k
  map_id X := by
    have ht := liftChainHomotopy (canonRes X) (canonRes X)
      (liftChainMap (canonRes X) (canonRes X) (AbHom.id X)) (ChainMap.id (canonRes X).complex)
      (fun x => by rw [liftChainMap_aug]; rfl)
    have h := (F.mapChainHomotopy ht).homologyMap_eq k
    rw [F.mapChainMap_id, ChainMap.homologyMap_id] at h
    exact h
  map_comp {X Y Z} g f := by
    have ht := liftChainHomotopy (canonRes X) (canonRes Z)
      (liftChainMap (canonRes X) (canonRes Z) (AbHom.comp g f))
      (ChainMap.comp (liftChainMap (canonRes Y) (canonRes Z) g)
                     (liftChainMap (canonRes X) (canonRes Y) f))
      (fun x => by
        dsimp only [ChainMap.comp, AbHom.comp]
        rw [liftChainMap_aug (canonRes X) (canonRes Z),
            liftChainMap_aug (canonRes Y) (canonRes Z),
            liftChainMap_aug (canonRes X) (canonRes Y)])
    have h := (F.mapChainHomotopy ht).homologyMap_eq k
    rw [F.mapChainMap_comp, ChainMap.homologyMap_comp] at h
    exact h
  map_add {X Y} f g := by
    have ht := liftChainHomotopy (canonRes X) (canonRes Y)
      (liftChainMap (canonRes X) (canonRes Y) (AbHom.add f g))
      (ChainMap.add (liftChainMap (canonRes X) (canonRes Y) f)
                    (liftChainMap (canonRes X) (canonRes Y) g))
      (fun x => by
        dsimp only [ChainMap.add, AbHom.add]
        rw [liftChainMap_aug, (canonRes Y).aug.map_add, liftChainMap_aug, liftChainMap_aug])
    have h := (F.mapChainHomotopy ht).homologyMap_eq k
    rw [F.mapChainMap_add, ChainMap.homologyMap_add] at h
    exact h

/-- Natural augmentation `ε_P : H_0(F(P)) → F(X)` for any projective resolution `P` of `X`. -/
private def resAug (F : AddFunctor.{u}) {X : AbGrp.{u}} (P : ProjRes X) :
    AbHom (Homology (F.mapComplex P.complex) 0) (F.obj X) where
  toFun := Quot.lift
    (fun x => (F.map P.aug).toFun x.val)
    (fun x y ⟨z, hz⟩ => by
      have h0 : AbHom.comp P.aug (P.complex.d 0) = AbHom.zero (P.complex.obj 1) X := by
        apply AbHom.ext; intro w; exact P.exact0.1 w
      have hF0 := congrArg F.map h0
      rw [F.map_comp, F.map_zero_hom] at hF0
      have hsub : (F.obj X).add ((F.map P.aug).toFun x.val)
          ((F.obj X).neg ((F.map P.aug).toFun y.val)) = (F.obj X).zero :=
        ((F.map P.aug).map_sub x.val y.val).symm.trans
          ((congrArg (F.map P.aug).toFun hz).trans (congrArg (fun g => g.toFun z) hF0))
      exact ((F.obj X).sub_eq_zero_iff _ _).mp hsub)
  map_add qx qy := by
    induction qx using Quot.ind with | _ x =>
    induction qy using Quot.ind with | _ y =>
    exact (F.map P.aug).map_add x.val y.val

private noncomputable def augNat (F : AddFunctor.{u}) (X : AbGrp.{u}) :
    AbHom ((leftDerived F 0).obj X) (F.obj X) :=
  resAug F (canonRes X)

private theorem augNat_natural (F : AddFunctor.{u}) {X Y : AbGrp.{u}} (f : AbHom X Y) :
    AbHom.comp (F.map f) (augNat F X) = AbHom.comp (augNat F Y) ((leftDerived F 0).map f) := by
  apply AbHom.ext; intro qx
  induction qx using Quot.ind with | _ x =>
  dsimp only [AbHom.comp, augNat, resAug, leftDerived, ChainMap.homologyMap,
              ChainMap.toCycle, AddFunctor.mapChainMap]
  have h : AbHom.comp f (canonRes X).aug =
      AbHom.comp (canonRes Y).aug ((liftChainMap (canonRes X) (canonRes Y) f).f 0) := by
    apply AbHom.ext; intro w; exact (liftChainMap_aug (canonRes X) (canonRes Y) f w).symm
  have hF := congrArg F.map h
  rw [F.map_comp, F.map_comp] at hF
  exact congrArg (fun g => g.toFun x.val) hF

/-- The exactness-defect functor `I₁ F(X) = ker(ε_X : L_0 F(X) → F(X))`. -/
private noncomputable def defectFunctor (F : AddFunctor.{u}) : AddFunctor.{u} where
  obj X := KernelGrp (augNat F X)
  map {X Y} f :=
    { toFun := fun x => ⟨((leftDerived F 0).map f).toFun x.val, by
        have h := congrArg (fun g => g.toFun x.val) (augNat_natural F f)
        dsimp only [AbHom.comp] at h
        rw [← h, x.property, (F.map f).map_zero]⟩
      map_add := fun x y => Subtype.ext (((leftDerived F 0).map f).map_add x.val y.val) }
  map_id X := by
    apply AbHom.ext; intro x; apply Subtype.ext
    exact congrArg (fun g => g.toFun x.val) ((leftDerived F 0).map_id X)
  map_comp {X Y Z} g f := by
    apply AbHom.ext; intro x; apply Subtype.ext
    exact congrArg (fun m => m.toFun x.val) ((leftDerived F 0).map_comp g f)
  map_add {X Y} f g := by
    apply AbHom.ext; intro x; apply Subtype.ext
    exact congrArg (fun m => m.toFun x.val) ((leftDerived F 0).map_add f g)

/-- Projective resolution starting with a given projective presentation `0 → A → B → C → 0`. -/
private noncomputable def sesProjStep (ses : ShortExactSeq.{u}) :
    Nat → Σ P : AbGrp.{u}, Σ K : AbGrp.{u}, AbHom K P
  | 0 => ⟨ses.B, ses.A, ses.i⟩
  | n + 1 =>
    let s := sesProjStep ses n
    let P' := FreeAb s.2.1.Carrier
    let dn : AbHom P' s.1 := AbHom.comp s.2.2 (freeAug s.2.1)
    ⟨P', KernelGrp dn, kerIncl dn⟩

private noncomputable def sesProjRes (ses : ShortExactSeq.{u}) (hB : IsProjective ses.B) :
    ProjRes ses.C where
  complex :=
    { obj := fun n => (sesProjStep ses n).1
      d := fun n => AbHom.comp (sesProjStep ses n).2.2 (freeAug (sesProjStep ses n).2.1)
      d_sq := fun n x => by
        dsimp only [AbHom.comp]
        exact ((freeAug (sesProjStep ses (n + 1)).2.1).toFun x).property }
  aug := ses.p
  proj n := by
    cases n with
    | zero => exact hB
    | succ m => exact isProjective_freeAb (sesProjStep ses m).2.1.Carrier
  aug_surj := ses.p_surj
  exact0 := by
    constructor
    · intro a
      dsimp only [AbHom.comp, sesProjStep]
      exact ses.exact_mid.1 ((freeAug ses.A).toFun a)
    · intro b hb
      rcases ses.exact_mid.2 b hb with ⟨a, ha⟩
      exact ⟨freeSingle a, (congrArg ses.i.toFun (freeLift_single (fun y => y) a)).trans ha⟩
  exact_succ n := by
    constructor
    · intro a
      dsimp only [AbHom.comp]
      exact ((freeAug (sesProjStep ses (n + 1)).2.1).toFun a).property
    · intro b hb
      let kb : (sesProjStep ses (n + 1)).2.1.Carrier := ⟨b, hb⟩
      exact ⟨freeSingle kb, congrArg Subtype.val (freeLift_single (fun y => y) kb)⟩

/-- For any outer-exact functor `F` and projective presentation `ses`, `I₁ F(C) ≅ MiddleHomology F ses`. -/
private noncomputable def defectIsoMidHom (F : AddFunctor.{u}) (hF : IsOuterExact F)
    (ses : ShortExactSeq.{u}) (hB : IsProjective ses.B) :
    AbIso ((defectFunctor F).obj ses.C) (MiddleHomology F ses) :=
  let P := canonRes ses.C
  let Q := sesProjRes ses hB
  let eH := projResHomologyIso F P Q 0
  have he_aug : ∀ q, (resAug F Q).toFun (eH.toHom.toFun q) = (augNat F ses.C).toFun q := by
    intro q
    induction q using Quot.ind with | _ x =>
    dsimp only [eH, projResHomologyIso, resAug, augNat, ChainMap.homologyMap,
                ChainMap.toCycle, AddFunctor.mapChainMap]
    have h : AbHom.comp Q.aug ((liftChainMap P Q (AbHom.id ses.C)).f 0) = P.aug := by
      apply AbHom.ext; intro w; exact liftChainMap_aug P Q (AbHom.id ses.C) w
    have hF' := congrArg F.map h
    rw [F.map_comp] at hF'
    exact congrArg (fun g => g.toFun x.val) hF'
  have he_aug_inv : ∀ q, (augNat F ses.C).toFun (eH.invHom.toFun q) = (resAug F Q).toFun q := by
    intro q
    rw [← he_aug, eH.right_inv]
  let eKer : AbIso (KernelGrp (augNat F ses.C)) (KernelGrp (resAug F Q)) :=
    { toHom :=
        { toFun := fun x => ⟨eH.toHom.toFun x.val, (he_aug x.val).trans x.property⟩
          map_add := fun x y => Subtype.ext (eH.toHom.map_add x.val y.val) }
      invHom :=
        { toFun := fun y => ⟨eH.invHom.toFun y.val, by rw [he_aug_inv, y.property]⟩
          map_add := fun x y => Subtype.ext (eH.invHom.map_add x.val y.val) }
      left_inv := fun x => Subtype.ext (eH.left_inv x.val)
      right_inv := fun y => Subtype.ext (eH.right_inv y.val) }
  have hrel_iff : ∀ x y : (CycleGrp (F.mapComplex Q.complex) 0).Carrier,
      HomRel (F.mapComplex Q.complex) 0 x y ↔
      ∃ a : (F.obj ses.A).Carrier,
        (F.obj ses.B).add x.val ((F.obj ses.B).neg y.val) = (F.map ses.i).toFun a := by
    intro x y
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨(F.map (freeAug ses.A)).toFun z, ?_⟩
      change (F.obj ses.B).add x.val ((F.obj ses.B).neg y.val) =
        (F.map (AbHom.comp ses.i (freeAug ses.A))).toFun z at hz
      rw [F.map_comp] at hz
      exact hz
    · rintro ⟨a, ha⟩
      rcases hF.2 (freeAug ses.A) (freeAug_surj ses.A) a with ⟨z, hz⟩
      refine ⟨z, ?_⟩
      change (F.obj ses.B).add x.val ((F.obj ses.B).neg y.val) =
        (F.map (AbHom.comp ses.i (freeAug ses.A))).toFun z
      rw [F.map_comp]
      dsimp only [AbHom.comp]
      rw [hz, ha]
  let midToKer : AbHom (MiddleHomology F ses) (KernelGrp (resAug F Q)) :=
    { toFun := Quot.lift
        (fun x => ⟨Quot.mk (HomRel (F.mapComplex Q.complex) 0) ⟨x.val, trivial⟩, x.property⟩)
        (fun x y ⟨a, ha⟩ =>
          Subtype.ext (Quot.sound ((hrel_iff ⟨x.val, trivial⟩ ⟨y.val, trivial⟩).mpr ⟨a, ha⟩)))
      map_add := fun m₁ m₂ => by
        induction m₁ using Quot.ind with | _ x₁ =>
        induction m₂ using Quot.ind with | _ x₂ =>
        rfl }
  have hmid_inj : IsInjective midToKer := by
    intro m₁ m₂ hm
    induction m₁ using Quot.ind with | _ x₁ =>
    induction m₂ using Quot.ind with | _ x₂ =>
    have hq : Quot.mk (HomRel (F.mapComplex Q.complex) 0) ⟨x₁.val, trivial⟩ =
        Quot.mk (HomRel (F.mapComplex Q.complex) 0) ⟨x₂.val, trivial⟩ :=
      congrArg Subtype.val hm
    have hrel := (quot_eq_iff_homRel (F.mapComplex Q.complex) 0 _ _).mp hq
    exact Quot.sound ((hrel_iff ⟨x₁.val, trivial⟩ ⟨x₂.val, trivial⟩).mp hrel)
  have hmid_surj : IsSurjective midToKer := by
    rintro ⟨q, hq⟩
    induction q using Quot.ind with | _ x =>
    exact ⟨Quot.mk (MidHomRel F ses) ⟨x.val, hq⟩, rfl⟩
  let eMid := (abIsoOfBijective midToKer hmid_inj hmid_surj).symm
  AbIso.trans eKer eMid

/-- Trivial projective resolution `0 → P → P → 0` for a projective abelian group `P`. -/
private def trivProjRes (P : AbGrp.{u}) (hP : IsProjective P) : ProjRes P where
  complex :=
    { obj := fun n => match n with | 0 => P | _ + 1 => ZeroAb.{u}
      d := fun n => match n with
        | 0 => AbHom.zero ZeroAb.{u} P
        | _ + 1 => AbHom.zero ZeroAb.{u} ZeroAb.{u}
      d_sq := fun n _ => by cases n <;> rfl }
  aug := AbHom.id P
  proj n := by cases n with | zero => exact hP | succ _ => exact isProjective_zeroAb
  aug_surj := fun y => ⟨y, rfl⟩
  exact0 := ⟨fun _ => rfl, fun b hb => ⟨PUnit.unit, hb.symm⟩⟩
  exact_succ n := by
    cases n with
    | zero => exact ⟨fun _ => rfl, fun _ _ => ⟨PUnit.unit, rfl⟩⟩
    | succ _ => exact ⟨fun _ => rfl, fun _ _ => ⟨PUnit.unit, rfl⟩⟩

private theorem vanish_proj_defect (F : AddFunctor.{u}) (P : AbGrp.{u}) (hP : IsProjective P) :
    IsZeroAb ((defectFunctor F).obj P) := by
  let Q := trivProjRes P hP
  let eH := projResHomologyIso F (canonRes P) Q 0
  have he_aug : ∀ q, (resAug F Q).toFun (eH.toHom.toFun q) = (augNat F P).toFun q := by
    intro q
    induction q using Quot.ind with | _ x =>
    dsimp only [eH, projResHomologyIso, resAug, augNat, ChainMap.homologyMap,
                ChainMap.toCycle, AddFunctor.mapChainMap]
    have h : AbHom.comp Q.aug ((liftChainMap (canonRes P) Q (AbHom.id P)).f 0) = (canonRes P).aug := by
      apply AbHom.ext; intro w; exact liftChainMap_aug (canonRes P) Q (AbHom.id P) w
    have hF' := congrArg F.map h
    rw [F.map_comp] at hF'
    exact congrArg (fun g => g.toFun x.val) hF'
  intro x
  apply Subtype.ext
  have hx0 : (resAug F Q).toFun (eH.toHom.toFun x.val) = (F.obj P).zero := (he_aug x.val).trans x.property
  have heq0 : eH.toHom.toFun x.val = (Homology (F.mapComplex Q.complex) 0).zero := by
    generalize hq : eH.toHom.toFun x.val = q at hx0 ⊢
    induction q using Quot.ind with | _ y =>
    apply Quot.sound
    refine ⟨(F.obj ZeroAb).zero, ?_⟩
    have hy : y.val = (F.obj P).zero := by
      have h1 : (F.map (AbHom.id P)).toFun y.val = (F.obj P).zero := hx0
      rw [F.map_id] at h1
      exact h1
    change (F.obj P).add y.val ((F.obj P).neg (F.obj P).zero) =
      (F.map (AbHom.zero ZeroAb P)).toFun (F.obj ZeroAb).zero
    rw [hy, (F.obj P).neg_zero, (F.obj P).add_zero, F.map_zero_hom]
    rfl
  rw [← eH.left_inv x.val, heq0]
  exact eH.invHom.map_zero

private theorem vanish_proj_higher (F : AddFunctor.{u}) (k : Nat) (P : AbGrp.{u})
    (hP : IsProjective P) : IsZeroAb ((leftDerived F (k + 1)).obj P) := by
  let Q := trivProjRes P hP
  let eH := projResHomologyIso F (canonRes P) Q (k + 1)
  apply isZeroAb_of_iso eH
  intro q
  induction q using Quot.ind with | _ y =>
  apply congrArg (Quot.mk _)
  apply Subtype.ext
  exact F.isZero_zeroAb y.val

private theorem exact_iff_defect_zero (F : AddFunctor.{u}) (hF : IsOuterExact F) :
    IsExact F ↔ ∀ X : AbGrp.{u}, IsZeroAb ((defectFunctor F).obj X) := by
  constructor
  · intro hex X
    let ses : ShortExactSeq.{u} :=
      { A := KernelGrp (freeAug X)
        B := FreeAb X.Carrier
        C := X
        i := kerIncl (freeAug X)
        p := freeAug X
        i_inj := kerIncl_inj (freeAug X)
        p_surj := freeAug_surj X
        exact_mid := isExactAt_kerIncl (freeAug X) }
    have e := defectIsoMidHom F hF ses (isProjective_freeAb X.Carrier)
    apply isZeroAb_of_iso e
    intro m
    induction m using Quot.ind with | _ b =>
    rcases (hex ses).2.2.2 b.val b.property with ⟨a, ha⟩
    apply Quot.sound
    refine ⟨a, ?_⟩
    dsimp only [MiddleHomology]
    rw [(F.obj ses.B).neg_zero, (F.obj ses.B).add_zero]
    exact ha.symm
  · intro hzero ses
    refine ⟨hF.1 ses.i ses.i_inj, hF.2 ses.p ses.p_surj, ?_, ?_⟩
    · intro a
      have h0 : AbHom.comp ses.p ses.i = AbHom.zero ses.A ses.C := by
        apply AbHom.ext; intro x; exact ses.exact_mid.1 x
      have hF0 := congrArg F.map h0
      rw [F.map_comp, F.map_zero_hom] at hF0
      exact congrArg (fun g => g.toFun a) hF0
    · intro b hb
      let augB := freeAug ses.B
      let qp : AbHom (FreeAb ses.B.Carrier) ses.C := AbHom.comp ses.p augB
      have hqp_surj : IsSurjective qp := by
        intro c
        rcases ses.p_surj c with ⟨b0, hb0⟩
        rcases freeAug_surj ses.B b0 with ⟨q0, hq0⟩
        exact ⟨q0, by dsimp only [qp, AbHom.comp]; rw [hq0, hb0]⟩
      let ses' : ShortExactSeq.{u} :=
        { A := KernelGrp qp
          B := FreeAb ses.B.Carrier
          C := ses.C
          i := kerIncl qp
          p := qp
          i_inj := kerIncl_inj qp
          p_surj := hqp_surj
          exact_mid := isExactAt_kerIncl qp }
      have e := defectIsoMidHom F hF ses' (isProjective_freeAb ses.B.Carrier)
      have hmid0 : IsZeroAb (MiddleHomology F ses') :=
        isZeroAb_of_iso e.symm (hzero ses.C)
      rcases hF.2 augB (freeAug_surj ses.B) b with ⟨q, hq⟩
      have hqpq : (F.map qp).toFun q = (F.obj ses.C).zero := by
        dsimp only [qp]
        rw [F.map_comp]
        dsimp only [AbHom.comp]
        rw [hq, hb]
      have hmq : Quot.mk (MidHomRel F ses') ⟨q, hqpq⟩ = (MiddleHomology F ses').zero :=
        hmid0 _
      have hz0 : ∃ k : (F.obj ses'.A).Carrier, (F.obj ses'.B).zero = (F.map ses'.i).toFun k :=
        ⟨(F.obj ses'.A).zero, ((F.map ses'.i).map_zero).symm⟩
      have hq_im : ∃ k : (F.obj ses'.A).Carrier, q = (F.map ses'.i).toFun k := by
        have hp : Quot.lift
            (fun y => ∃ k : (F.obj ses'.A).Carrier, y.val = (F.map ses'.i).toFun k)
            (fun _ _ ⟨a, ha⟩ => propext ⟨
              fun ⟨k, hk⟩ => ⟨(F.obj ses'.A).add k ((F.obj ses'.A).neg a), by
                rw [(F.map ses'.i).map_sub, ← hk, ← ha, (F.obj ses'.B).neg_add,
                    (F.obj ses'.B).neg_neg, ← (F.obj ses'.B).add_assoc,
                    (F.obj ses'.B).add_right_neg, (F.obj ses'.B).zero_add]⟩,
              fun ⟨k, hk⟩ => ⟨(F.obj ses'.A).add a k, by
                rw [(F.map ses'.i).map_add, ← ha, ← hk, (F.obj ses'.B).add_assoc,
                    (F.obj ses'.B).add_left_neg, (F.obj ses'.B).add_zero]⟩⟩)
            (MiddleHomology F ses').zero := hz0
        rw [← hmq] at hp
        exact hp
      rcases hq_im with ⟨k, hk⟩
      let g : AbHom (KernelGrp qp) ses.A :=
        { toFun := fun x => Classical.choose (ses.exact_mid.2 (augB.toFun x.val) x.property)
          map_add := fun x y => by
            apply ses.i_inj
            rw [ses.i.map_add,
                Classical.choose_spec (ses.exact_mid.2 (augB.toFun ((KernelGrp qp).add x y).val) ((KernelGrp qp).add x y).property),
                Classical.choose_spec (ses.exact_mid.2 (augB.toFun x.val) x.property),
                Classical.choose_spec (ses.exact_mid.2 (augB.toFun y.val) y.property)]
            exact augB.map_add x.val y.val }
      have hfac : AbHom.comp ses.i g = AbHom.comp augB ses'.i := by
        apply AbHom.ext; intro x
        dsimp only [AbHom.comp, g, ses', kerIncl]
        exact Classical.choose_spec (ses.exact_mid.2 (augB.toFun x.val) x.property)
      have hFfac := congrArg F.map hfac
      rw [F.map_comp, F.map_comp] at hFfac
      refine ⟨(F.map g).toFun k, ?_⟩
      have hstep := congrArg (fun m => m.toFun k) hFfac
      dsimp only [AbHom.comp] at hstep
      rw [hstep, ← hk, hq]

private theorem exact_higher_vanish (F : AddFunctor.{u}) (hF : IsOuterExact F) (hex : IsExact F)
    (k : Nat) (X : AbGrp.{u}) : IsZeroAb ((leftDerived F (k + 1)).obj X) := by
  intro q
  induction q using Quot.ind with | _ x =>
  apply Quot.sound
  let s := canonStep X k
  have hincl_inj : IsInjective s.2.2 := by
    cases k with
    | zero => exact kerIncl_inj (freeAug X)
    | succ m => exact kerIncl_inj _
  have hFincl_inj : IsInjective (F.map s.2.2) := hF.1 s.2.2 hincl_inj
  have hx_cyc : (F.map (AbHom.comp s.2.2 (freeAug s.2.1))).toFun x.val = (F.obj s.1).zero := x.property
  rw [F.map_comp] at hx_cyc
  have haug_zero : (F.map (freeAug s.2.1)).toFun x.val = (F.obj s.2.1).zero := by
    apply hFincl_inj
    rw [(F.map s.2.2).map_zero]
    exact hx_cyc
  let ses : ShortExactSeq.{u} :=
    { A := KernelGrp (freeAug s.2.1)
      B := FreeAb s.2.1.Carrier
      C := s.2.1
      i := kerIncl (freeAug s.2.1)
      p := freeAug s.2.1
      i_inj := kerIncl_inj (freeAug s.2.1)
      p_surj := freeAug_surj s.2.1
      exact_mid := isExactAt_kerIncl (freeAug s.2.1) }
  rcases (hex ses).2.2.2 x.val haug_zero with ⟨z, hz⟩
  let e : AbHom (KernelGrp (freeAug s.2.1)) (canonStep X (k + 1)).2.1 :=
    { toFun := fun w => ⟨w.val, by
        change s.2.2.toFun ((freeAug s.2.1).toFun w.val) = s.1.zero
        rw [w.property, s.2.2.map_zero]⟩
      map_add := fun _ _ => rfl }
  have he_comp : AbHom.comp (canonStep X (k + 1)).2.2 e = kerIncl (freeAug s.2.1) := rfl
  let z' := (F.map e).toFun z
  rcases hF.2 (freeAug (canonStep X (k + 1)).2.1) (freeAug_surj _) z' with ⟨y, hy⟩
  refine ⟨y, ?_⟩
  have hxv : x.val = (F.map (AbHom.comp (canonStep X (k + 1)).2.2 (freeAug (canonStep X (k + 1)).2.1))).toFun y := by
    rw [F.map_comp]
    dsimp only [AbHom.comp]
    rw [hy]
    have hFe := congrArg F.map he_comp
    rw [F.map_comp] at hFe
    have hstep := congrArg (fun m => m.toFun z) hFe
    dsimp only [AbHom.comp] at hstep
    change x.val = (F.map (canonStep X (k + 1)).2.2).toFun ((F.map e).toFun z)
    rw [hstep]
    exact hz.symm
  have hsub : (F.obj (canonStep X (k + 1)).1).add x.val ((F.obj (canonStep X (k + 1)).1).neg (F.obj (canonStep X (k + 1)).1).zero) = x.val := by
    rw [(F.obj (canonStep X (k + 1)).1).neg_zero]
    exact (F.obj (canonStep X (k + 1)).1).add_zero x.val
  exact hsub.trans hxv

/-- Construct the full `OuterDerivedData F` for any outer-exact additive functor `F`. -/
private noncomputable def buildOuterDerivedData (F : AddFunctor.{u}) (hF : IsOuterExact F) :
    OuterDerivedData.{u} F where
  L := leftDerived F
  I₁ := defectFunctor F
  ε := augNat F
  ι X := kerIncl (augNat F X)
  ε_nat := augNat_natural F
  ι_nat _ := rfl
  ι_inj X := kerIncl_inj (augNat F X)
  ε_surj X := by
    intro y
    rcases hF.2 (canonRes X).aug (canonRes X).aug_surj y with ⟨x, hx⟩
    exact ⟨Quot.mk _ ⟨x, trivial⟩, hx⟩
  exact_seq X := isExactAt_kerIncl (augNat F X)
  mid_hom_iso ses hB := ⟨defectIsoMidHom F hF ses hB⟩
  vanish_proj_I₁ := vanish_proj_defect F
  vanish_proj_L := vanish_proj_higher F
  exact_iff := exact_iff_defect_zero F hF
  exact_higher_zero hex := exact_higher_vanish F hF hex

end DerivedFunctors

section MotivatingExample

private theorem mulImage_outerExact (n : Nat) : IsOuterExact (mulImageFunctor.{u} n) := by
  constructor
  · intro A B f hfinj a b hab
    apply Subtype.ext
    exact hfinj a.val b.val (congrArg Subtype.val hab)
  · intro A B f hfsurj y
    rcases y with ⟨yv, x, hx⟩
    rcases hfsurj x with ⟨a, ha⟩
    refine ⟨⟨nsmul n a, ⟨a, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    change f.toFun (nsmul n a) = yv
    rw [f.map_nsmul, ha, hx]

/-- Natural multiplication-by-`n` homomorphism `X → nX`. -/
private def mulToImage (n : Nat) (X : AbGrp.{u}) : AbHom X (mulImageGrp n X) where
  toFun x := ⟨nsmul n x, ⟨x, rfl⟩⟩
  map_add x y := Subtype.ext (nsmul_add_right X n x y)

private theorem mulToImage_bijective_free {S : Type u} {n : Nat} (hn : 1 ≤ n) :
    IsInjective (mulToImage n (FreeAb S)) ∧ IsSurjective (mulToImage n (FreeAb S)) := by
  constructor
  · intro x y hxy
    have hval : nsmul n x = nsmul n y := congrArg Subtype.val hxy
    have hsub : nsmul n ((FreeAb S).add x ((FreeAb S).neg y)) = (FreeAb S).zero := by
      rw [nsmul_add_right, nsmul_neg, hval, (FreeAb S).add_right_neg]
    exact ((FreeAb S).sub_eq_zero_iff x y).mp (freeAb_torsionFree hn _ hsub)
  · rintro ⟨yv, x, hx⟩
    exact ⟨x, Subtype.ext hx⟩

/-- Levelwise isomorphism `canonRes X ≅ F_n(canonRes X)` for `n ≥ 1`. -/
private noncomputable def mulImageResIso {n : Nat} (hn : 1 ≤ n) (X : AbGrp.{u}) (k : Nat) :
    AbIso ((canonRes X).complex.obj k)
          (((mulImageFunctor.{u} n).mapComplex (canonRes X).complex).obj k) := by
  have hfree := canonStep_obj_eq X k
  let f := mulToImage n ((canonRes X).complex.obj k)
  have hbij : IsInjective f ∧ IsSurjective f := by
    rcases hfree with ⟨S, hS⟩
    change IsInjective (mulToImage n (canonStep X k).1) ∧ IsSurjective (mulToImage n (canonStep X k).1)
    rw [hS]
    exact mulToImage_bijective_free hn
  exact abIsoOfBijective f hbij.1 hbij.2

private noncomputable def mulImageHomologyIso {n : Nat} (hn : 1 ≤ n) (X : AbGrp.{u}) (k : Nat) :
    AbIso (Homology (canonRes X).complex k)
          (((leftDerived (mulImageFunctor.{u} n) k).obj X)) :=
  let φ : ChainMap (canonRes X).complex ((mulImageFunctor.{u} n).mapComplex (canonRes X).complex) :=
    { f := fun m => (mulImageResIso hn X m).toHom
      comm := fun m x => Subtype.ext (((canonRes X).complex.d m).map_nsmul n x) }
  let ψ : ChainMap ((mulImageFunctor.{u} n).mapComplex (canonRes X).complex) (canonRes X).complex :=
    { f := fun m => (mulImageResIso hn X m).invHom
      comm := fun m y => by
        have hleft := (mulImageResIso hn X m).left_inv
        have hright := (mulImageResIso hn X (m + 1)).right_inv
        have hcomm := φ.comm m ((mulImageResIso hn X (m + 1)).invHom.toFun y)
        rw [hright y] at hcomm
        calc
          ((canonRes X).complex.d m).toFun ((mulImageResIso hn X (m + 1)).invHom.toFun y)
              = (mulImageResIso hn X m).invHom.toFun
                  ((mulImageResIso hn X m).toHom.toFun
                    (((canonRes X).complex.d m).toFun ((mulImageResIso hn X (m + 1)).invHom.toFun y))) :=
                (hleft _).symm
          _ = (mulImageResIso hn X m).invHom.toFun
                  ((((mulImageFunctor n).mapComplex (canonRes X).complex).d m).toFun y) :=
                congrArg (mulImageResIso hn X m).invHom.toFun hcomm.symm }
  { toHom := φ.homologyMap k
    invHom := ψ.homologyMap k
    left_inv := fun q => by
      induction q using Quot.ind with | _ x =>
      apply congrArg (Quot.mk _)
      exact Subtype.ext ((mulImageResIso hn X k).left_inv x.val)
    right_inv := fun q => by
      induction q using Quot.ind with | _ y =>
      apply congrArg (Quot.mk _)
      exact Subtype.ext ((mulImageResIso hn X k).right_inv y.val) }

/-- `H_0(canonRes X) ≅ X` via the augmentation `freeAug X`. -/
private noncomputable def canonResH0Iso (X : AbGrp.{u}) :
    AbIso (Homology (canonRes X).complex 0) X :=
  let g : AbHom (Homology (canonRes X).complex 0) X :=
    { toFun := Quot.lift
        (fun x => (canonRes X).aug.toFun x.val)
        (fun x y ⟨z, hz⟩ => by
          have hsub : X.add ((canonRes X).aug.toFun x.val)
              (X.neg ((canonRes X).aug.toFun y.val)) = X.zero := by
            rw [← (canonRes X).aug.map_sub, hz, (canonRes X).exact0.1 z]
          exact (X.sub_eq_zero_iff _ _).mp hsub)
      map_add := fun qx qy => by
        induction qx using Quot.ind with | _ x =>
        induction qy using Quot.ind with | _ y =>
        exact (canonRes X).aug.map_add x.val y.val }
  have hinj : IsInjective g := by
    intro qx qy hxy
    induction qx using Quot.ind with | _ x =>
    induction qy using Quot.ind with | _ y =>
    have hsub : (canonRes X).aug.toFun (((canonRes X).complex.obj 0).add x.val
        (((canonRes X).complex.obj 0).neg y.val)) = X.zero := by
      rw [(canonRes X).aug.map_sub]
      exact (X.sub_eq_zero_iff _ _).mpr hxy
    rcases (canonRes X).exact0.2 _ hsub with ⟨z, hz⟩
    exact Quot.sound ⟨z, hz.symm⟩
  have hsurj : IsSurjective g := by
    intro x
    rcases (canonRes X).aug_surj x with ⟨p, hp⟩
    exact ⟨Quot.mk _ ⟨p, trivial⟩, hp⟩
  abIsoOfBijective g hinj hsurj

private theorem canonResHigherZero (X : AbGrp.{u}) (k : Nat) :
    IsZeroAb (Homology (canonRes X).complex (k + 1)) := by
  intro q
  induction q using Quot.ind with | _ x =>
  rcases ((canonRes X).exact_succ k).2 x.val x.property with ⟨z, hz⟩
  apply Quot.sound
  refine ⟨z, ?_⟩
  change ((canonRes X).complex.obj (k + 1)).add x.val
    (((canonRes X).complex.obj (k + 1)).neg ((canonRes X).complex.obj (k + 1)).zero) =
    ((canonRes X).complex.d (k + 1)).toFun z
  rw [((canonRes X).complex.obj (k + 1)).neg_zero,
      ((canonRes X).complex.obj (k + 1)).add_zero]
  exact hz.symm

private theorem zmod_nsmul_one (n : Nat) (hn : 1 ≤ n) (m : Nat) :
    nsmul (A := zmodAbGrp.{u} n hn) m ⟨⟨1 % n, Nat.mod_lt 1 (by omega)⟩⟩ =
      ⟨⟨m % n, Nat.mod_lt m (by omega)⟩⟩ := by
  induction m with
  | zero =>
    apply congrArg ULift.up
    apply Fin.ext
    dsimp only [nsmul, zmodAbGrp]
    rw [Nat.zero_mod]
  | succ k ih =>
    dsimp only [nsmul]
    rw [ih]
    apply congrArg ULift.up
    apply Fin.ext
    dsimp only [zmodAbGrp]
    rw [Nat.mod_add_mod, Nat.add_mod_mod]

end MotivatingExample

/-- Every outer-exact (image-preserving) additive functor `F : Ab → Ab` admits a
    derived system `(L_k F, I_1 F)` measuring its failure to be exact, and on the
    motivating example `F_n(X) = nX` (`n ≥ 1`), `F_n` is outer exact with
    `L_0 F_n(X) ≅ X`, `I_1 F_n(X) ≅ X[n]`, `L_{k+1} F_n(X) = 0`, and for `n ≥ 2`,
    `I_1 F_n(ℤ/nℤ) ≠ 0` and `F_n` is not exact. -/
private theorem main_proof :
    (∀ (F : AddFunctor.{u}), IsOuterExact F → Nonempty (OuterDerivedData.{u} F)) ∧
    (∀ (n : Nat) (hn : 1 ≤ n),
      IsOuterExact (mulImageFunctor.{u} n) ∧
      ∃ D : OuterDerivedData.{u} (mulImageFunctor.{u} n),
        (∀ X : AbGrp.{u}, Nonempty (AbIso ((D.L 0).obj X) X)) ∧
        (∀ X : AbGrp.{u}, Nonempty (AbIso (D.I₁.obj X) (torsionSubgrp n X))) ∧
        (∀ (k : Nat) (X : AbGrp.{u}), IsZeroAb ((D.L (k + 1)).obj X)) ∧
        (2 ≤ n → ¬ IsZeroAb (D.I₁.obj (zmodAbGrp n hn)) ∧ ¬ IsExact (mulImageFunctor.{u} n))) := by
  constructor
  · intro F hF
    exact ⟨buildOuterDerivedData F hF⟩
  · intro n hn
    refine ⟨mulImage_outerExact n, buildOuterDerivedData (mulImageFunctor.{u} n) (mulImage_outerExact n), ?_, ?_, ?_, ?_⟩
    · intro X
      exact ⟨AbIso.trans (mulImageHomologyIso hn X 0).symm (canonResH0Iso X)⟩
    · intro X
      let eL0 := AbIso.trans (mulImageHomologyIso hn X 0).symm (canonResH0Iso X)
      have heps : ∀ q : ((leftDerived (mulImageFunctor.{u} n) 0).obj X).Carrier,
          ((augNat (mulImageFunctor.{u} n) X).toFun q).val = nsmul n (eL0.toHom.toFun q) := by
        intro q
        have hq : q = (mulImageHomologyIso hn X 0).toHom.toFun
            ((mulImageHomologyIso hn X 0).invHom.toFun q) :=
          ((mulImageHomologyIso hn X 0).right_inv q).symm
        generalize hq0 : (mulImageHomologyIso hn X 0).invHom.toFun q = q0 at hq
        rw [hq]
        induction q0 using Quot.ind with | _ x =>
        have hl : (mulImageHomologyIso hn X 0).invHom.toFun
            ((mulImageHomologyIso hn X 0).toHom.toFun (Quot.mk _ x)) = Quot.mk _ x :=
          (mulImageHomologyIso hn X 0).left_inv (Quot.mk _ x)
        change ((augNat (mulImageFunctor.{u} n) X).toFun
          ((mulImageHomologyIso hn X 0).toHom.toFun (Quot.mk _ x))).val =
          nsmul n ((canonResH0Iso X).toHom.toFun
            ((mulImageHomologyIso hn X 0).invHom.toFun
              ((mulImageHomologyIso hn X 0).toHom.toFun (Quot.mk _ x))))
        rw [hl]
        change (canonRes X).aug.toFun (nsmul n x.val) = nsmul n ((canonRes X).aug.toFun x.val)
        exact (canonRes X).aug.map_nsmul n x.val
      refine ⟨{
        toHom :=
          { toFun := fun k => ⟨eL0.toHom.toFun k.val, by
              rw [← heps k.val]
              exact congrArg Subtype.val k.property⟩
            map_add := fun a b => Subtype.ext (eL0.toHom.map_add a.val b.val) }
        invHom :=
          { toFun := fun t => ⟨eL0.invHom.toFun t.val, by
              apply Subtype.ext
              rw [heps (eL0.invHom.toFun t.val), eL0.right_inv t.val]
              exact t.property⟩
            map_add := fun a b => Subtype.ext (eL0.invHom.map_add a.val b.val) }
        left_inv := fun k => Subtype.ext (eL0.left_inv k.val)
        right_inv := fun t => Subtype.ext (eL0.right_inv t.val) }⟩
    · intro k X
      exact isZeroAb_of_iso (mulImageHomologyIso hn X (k + 1)).symm (canonResHigherZero X k)
    · intro hn2
      let Z := zmodAbGrp.{u} n hn
      let eL0 := AbIso.trans (mulImageHomologyIso hn Z 0).symm (canonResH0Iso Z)
      have heps : ∀ q : ((leftDerived (mulImageFunctor.{u} n) 0).obj Z).Carrier,
          ((augNat (mulImageFunctor.{u} n) Z).toFun q).val = nsmul n (eL0.toHom.toFun q) := by
        intro q
        have hq : q = (mulImageHomologyIso hn Z 0).toHom.toFun
            ((mulImageHomologyIso hn Z 0).invHom.toFun q) :=
          ((mulImageHomologyIso hn Z 0).right_inv q).symm
        generalize hq0 : (mulImageHomologyIso hn Z 0).invHom.toFun q = q0 at hq
        rw [hq]
        induction q0 using Quot.ind with | _ x =>
        have hl : (mulImageHomologyIso hn Z 0).invHom.toFun
            ((mulImageHomologyIso hn Z 0).toHom.toFun (Quot.mk _ x)) = Quot.mk _ x :=
          (mulImageHomologyIso hn Z 0).left_inv (Quot.mk _ x)
        change ((augNat (mulImageFunctor.{u} n) Z).toFun
          ((mulImageHomologyIso hn Z 0).toHom.toFun (Quot.mk _ x))).val =
          nsmul n ((canonResH0Iso Z).toHom.toFun
            ((mulImageHomologyIso hn Z 0).invHom.toFun
              ((mulImageHomologyIso hn Z 0).toHom.toFun (Quot.mk _ x))))
        rw [hl]
        change (canonRes Z).aug.toFun (nsmul n x.val) = nsmul n ((canonRes Z).aug.toFun x.val)
        exact (canonRes Z).aug.map_nsmul n x.val
      have htor_nz : ¬ IsZeroAb (torsionSubgrp n Z) := by
        intro hz
        let x1 : Z.Carrier := ⟨⟨1 % n, Nat.mod_lt 1 (by omega)⟩⟩
        have hx1_tor : nsmul n x1 = Z.zero := by
          rw [zmod_nsmul_one n hn n]
          apply congrArg ULift.up
          apply Fin.ext
          dsimp only [Z, zmodAbGrp]
          exact Nat.mod_self n
        have h0 := hz ⟨x1, hx1_tor⟩
        have hval := congrArg (fun t : (torsionSubgrp n Z).Carrier => t.val.down.val) h0
        dsimp only [torsionSubgrp, x1, Z, zmodAbGrp] at hval
        rw [Nat.mod_eq_of_lt (by omega)] at hval
        omega
      have hI1_nz : ¬ IsZeroAb ((defectFunctor (mulImageFunctor.{u} n)).obj Z) := by
        intro hz
        apply htor_nz
        intro t
        let k : ((defectFunctor (mulImageFunctor.{u} n)).obj Z).Carrier :=
          ⟨eL0.invHom.toFun t.val, by
            apply Subtype.ext
            rw [heps (eL0.invHom.toFun t.val), eL0.right_inv t.val]
            exact t.property⟩
        have hk0 := hz k
        have hkval : eL0.invHom.toFun t.val = ((leftDerived (mulImageFunctor.{u} n) 0).obj Z).zero :=
          congrArg Subtype.val hk0
        apply Subtype.ext
        calc
          t.val = eL0.toHom.toFun (eL0.invHom.toFun t.val) := (eL0.right_inv t.val).symm
          _ = eL0.toHom.toFun ((leftDerived (mulImageFunctor.{u} n) 0).obj Z).zero :=
              congrArg eL0.toHom.toFun hkval
          _ = Z.zero := eL0.toHom.map_zero
      refine ⟨hI1_nz, ?_⟩
      intro hex
      exact hI1_nz ((exact_iff_defect_zero (mulImageFunctor.{u} n) (mulImage_outerExact n)).mp hex Z)

end OMA.S_mo_463382

theorem OMA.solution : type_of% @OMA.S_mo_463382.main := @OMA.S_mo_463382.main_proof
