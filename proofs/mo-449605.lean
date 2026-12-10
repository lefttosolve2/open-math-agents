import OMAStatements.S_mo_449605

open OMA.S_mo_449605
open CategoryTheory MonoidalCategory BraidedCategory
open scoped MonObj ModObj

namespace OMA.P_mo_449605

universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable (A M : C) [MonObj A] [IsCommMonObj A] [ModObj A M]

def bin : (l r o : Bool) → l.toNat + r.toNat = o.toNat →
    (colorObject A M l ⊗ colorObject A M r ⟶ colorObject A M o)
  | false, false, false, _ => μ[A]
  | false, true, true, _ => γ[A,M]
  | true, false, true, _ => (β_ M A).hom ≫ γ[A,M]
  | false, false, true, h => by contradiction
  | false, true, false, h => by contradiction
  | true, false, false, h => by contradiction
  | true, true, false, h => by contradiction
  | true, true, true, h => by contradiction

def mark (s : TensorTree) : Bool := decide (s.markedInputs = 1)

lemma mark_eq (s : TensorTree) (c : Bool) (h : s.markedInputs = c.toNat) :
    mark s = c := by cases c <;> simp [mark, h]

lemma mark_nat (s : TensorTree) (h : s.markedInputs ≤ 1) :
    (mark s).toNat = s.markedInputs := by
  by_cases e : s.markedInputs = 1 <;> simp [mark, e] <;> omega

def op : (s : TensorTree) → (c : Bool) → s.markedInputs = c.toNat →
    (s.eval A M ⟶ colorObject A M c)
  | .unit, false, _ => η[A]
  | .unit, true, h => by contradiction
  | .leaf l, c, h => by
      have e : l = c := by cases l <;> cases c <;> simp_all [TensorTree.markedInputs]
      subst c
      exact 𝟙 _
  | .node s t, c, h =>
      have h' : s.markedInputs + t.markedInputs = c.toNat := h
      have hc : c.toNat ≤ 1 := by cases c <;> decide
      have hs := mark_nat s (by omega)
      have ht := mark_nat t (by omega)
      (op s (mark s) hs.symm ⊗ₘ op t (mark t) ht.symm) ≫
        bin A M (mark s) (mark t) c (by omega)

lemma sub (s t : TensorTree) (l r o : Bool) (hs : s.markedInputs = l.toNat)
    (ht : t.markedInputs = r.toNat) (h : l.toNat + r.toNat = o.toNat) :
    op A M (.node s t) o (by change s.markedInputs + t.markedInputs = o.toNat; omega) =
      (op A M s l hs ⊗ₘ op A M t r ht) ≫ bin A M l r o h := by
  have el := mark_eq s l hs
  have er := mark_eq t r ht
  subst l
  subst r
  rfl

lemma swapAA :
    (β_ A A).hom ▷ M ≫ (α_ A A M).hom ≫ A ◁ γ[A,M] ≫ γ[A,M] =
    (α_ A A M).hom ≫ A ◁ γ[A,M] ≫ γ[A,M] := by
  rw [← ModObj.mul_smul_self, ← comp_whiskerRight_assoc, IsCommMonObj.mul_comm]

lemma mixed :
    γ[A,M] ▷ A ≫ ((β_ M A).hom ≫ γ[A,M]) =
    (α_ A M A).hom ≫ A ◁ ((β_ M A).hom ≫ γ[A,M]) ≫ γ[A,M] := by
  rw [BraidedCategory.braiding_naturality_left_assoc]
  change (β_ (A ⊗ M) A).hom ≫ A ◁ γ[A,M] ≫ γ[A,M] = _
  rw [braiding_tensor_left_hom_assoc]
  simp only [Category.assoc, swapAA A M, Iso.inv_hom_id_assoc, whiskerLeft_comp]

lemma rightassoc :
    ((β_ M A).hom ≫ γ[A,M]) ▷ A ≫ ((β_ M A).hom ≫ γ[A,M]) =
    (α_ M A A).hom ≫ M ◁ μ[A] ≫ ((β_ M A).hom ≫ γ[A,M]) := by
  rw [comp_whiskerRight, Category.assoc, mixed A M, whiskerLeft_comp]
  simp only [Category.assoc]
  rw [← hexagon_forward_assoc, ← ModObj.mul_smul_self, ← braiding_naturality_right_assoc]

lemma binAssoc (l m r p q o : Bool)
    (hp : l.toNat + m.toNat = p.toNat) (hq : m.toNat + r.toNat = q.toNat)
    (ho : p.toNat + r.toNat = o.toNat) (ho' : l.toNat + q.toNat = o.toNat) :
    bin A M l m p hp ▷ colorObject A M r ≫ bin A M p r o ho =
    (α_ (colorObject A M l) (colorObject A M m) (colorObject A M r)).hom ≫
      colorObject A M l ◁ bin A M m r q hq ≫ bin A M l q o ho' := by
  cases l <;> cases m <;> cases r <;> cases p <;> cases q <;> cases o <;>
    first | contradiction | simp_all [bin, colorObject, mixed A M, rightassoc A M]

lemma binCross (loc : (β_ A M).hom ≫ (β_ M A).hom ≫ γ[A,M] = γ[A,M])
    (l r o : Bool) (h : l.toNat + r.toNat = o.toNat) (h' : r.toNat + l.toNat = o.toNat) :
    (β_ (colorObject A M l) (colorObject A M r)).hom ≫ bin A M r l o h' =
      bin A M l r o h := by
  cases l <;> cases r <;> cases o <;> first | contradiction | simp_all [bin, colorObject]

lemma binLeft (c : Bool) :
    η[A] ▷ colorObject A M c ≫ bin A M false c c (by simp) =
      (λ_ (colorObject A M c)).hom := by
  cases c <;> simp [bin, colorObject]

lemma binRight (c : Bool) :
    colorObject A M c ◁ η[A] ≫ bin A M c false c (by simp) =
      (ρ_ (colorObject A M c)).hom := by
  cases c <;> simp [bin, colorObject]

lemma marks {s t : TensorTree} {f : s.eval A M ⟶ t.eval A M}
    (mv : BraidMove A M s t f) : s.markedInputs = t.markedInputs := by
  induction mv <;> simp_all [TensorTree.markedInputs, Nat.add_assoc, Nat.add_comm]

lemma equiv (loc : (β_ A M).hom ≫ (β_ M A).hom ≫ γ[A,M] = γ[A,M])
    {s t : TensorTree} {f : s.eval A M ⟶ t.eval A M}
    (mv : BraidMove A M s t f) (c : Bool)
    (hs : s.markedInputs = c.toNat) (ht : t.markedInputs = c.toNat) :
    f ≫ op A M t c ht = op A M s c hs := by
  induction mv generalizing c with
  | reassociate s t r =>
      have hc : c.toNat ≤ 1 := by cases c <;> decide
      simp only [TensorTree.markedInputs] at hs ht
      have h1 := mark_nat s (by omega)
      have h2 := mark_nat t (by omega)
      have h3 := mark_nat r (by omega)
      have h4 := mark_nat (.node s t) (by change s.markedInputs + t.markedInputs ≤ 1; omega)
      have h5 := mark_nat (.node t r) (by change t.markedInputs + r.markedInputs ≤ 1; omega)
      simp only [TensorTree.markedInputs] at h4 h5
      rw [sub A M s (.node t r) (mark s) (mark (.node t r)) c h1.symm (by exact h5.symm) (by omega),
        sub A M (.node s t) r (mark (.node s t)) (mark r) c (by exact h4.symm) h3.symm (by omega),
        sub A M t r (mark t) (mark r) (mark (.node t r)) h2.symm h3.symm (by omega),
        sub A M s t (mark s) (mark t) (mark (.node s t)) h1.symm h2.symm (by omega)]
      let a := op A M s (mark s) h1.symm
      let b := op A M t (mark t) h2.symm
      let d := op A M r (mark r) h3.symm
      let p := bin A M (mark s) (mark t) (mark (.node s t)) (by omega)
      let q := bin A M (mark t) (mark r) (mark (.node t r)) (by omega)
      let x := bin A M (mark (.node s t)) (mark r) c (by omega)
      let y := bin A M (mark s) (mark (.node t r)) c (by omega)
      change (α_ (s.eval A M) (t.eval A M) (r.eval A M)).hom ≫
          (a ⊗ₘ ((b ⊗ₘ d) ≫ q)) ≫ y = (((a ⊗ₘ b) ≫ p) ⊗ₘ d) ≫ x
      rw [← tensorHom_comp_whiskerLeft, ← tensorHom_comp_whiskerRight]
      simp only [Category.assoc]
      rw [← associator_naturality_assoc]
      have e := binAssoc A M (mark s) (mark t) (mark r) (mark (.node s t))
        (mark (.node t r)) c (by omega) (by omega) (by omega) (by omega)
      change p ▷ colorObject A M (mark r) ≫ x =
        (α_ (colorObject A M (mark s)) (colorObject A M (mark t)) (colorObject A M (mark r))).hom ≫
          colorObject A M (mark s) ◁ q ≫ y at e
      rw [← e]
  | cross s t =>
      have hc : c.toNat ≤ 1 := by cases c <;> decide
      simp only [TensorTree.markedInputs] at hs ht
      have h1 := mark_nat s (by omega)
      have h2 := mark_nat t (by omega)
      rw [sub A M t s (mark t) (mark s) c h2.symm h1.symm (by omega),
        sub A M s t (mark s) (mark t) c h1.symm h2.symm (by omega)]
      change (β_ (s.eval A M) (t.eval A M)).hom ≫
          (op A M t (mark t) h2.symm ⊗ₘ op A M s (mark s) h1.symm) ≫
          bin A M (mark t) (mark s) c (by omega) =
        (op A M s (mark s) h1.symm ⊗ₘ op A M t (mark t) h2.symm) ≫
          bin A M (mark s) (mark t) c (by omega)
      rw [← braiding_naturality_assoc, binCross A M loc]
  | removeLeftUnit s =>
      rw [sub A M .unit s false c c rfl ht (by simp)]
      change (λ_ (s.eval A M)).hom ≫ op A M s c ht =
        (η[A] ⊗ₘ op A M s c ht) ≫ bin A M false c c (by simp)
      erw [tensorHom_def'_assoc, binLeft, leftUnitor_naturality]
  | removeRightUnit s =>
      rw [sub A M s .unit c false c ht rfl (by simp)]
      change (ρ_ (s.eval A M)).hom ≫ op A M s c ht =
        (op A M s c ht ⊗ₘ η[A]) ≫ bin A M c false c (by simp)
      erw [tensorHom_def_assoc, binRight, rightUnitor_naturality]
  | tensorLeft r mv ih =>
      rename_i s t f
      have hc : c.toNat ≤ 1 := by cases c <;> decide
      simp only [TensorTree.markedInputs] at hs ht
      have h1 := mark_nat r (by omega)
      have h2 := mark_nat s (by omega)
      have he := marks A M mv
      rw [sub A M r t (mark r) (mark s) c h1.symm (by omega) (by omega),
        sub A M r s (mark r) (mark s) c h1.symm h2.symm (by omega)]
      change (r.eval A M ◁ f) ≫
          (op A M r (mark r) h1.symm ⊗ₘ op A M t (mark s) (by omega)) ≫
          bin A M (mark r) (mark s) c (by omega) =
        (op A M r (mark r) h1.symm ⊗ₘ op A M s (mark s) h2.symm) ≫
          bin A M (mark r) (mark s) c (by omega)
      rw [whiskerLeft_comp_tensorHom_assoc, ih]
  | tensorRight r mv ih =>
      rename_i s t f
      have hc : c.toNat ≤ 1 := by cases c <;> decide
      simp only [TensorTree.markedInputs] at hs ht
      have h1 := mark_nat r (by omega)
      have h2 := mark_nat s (by omega)
      have he := marks A M mv
      rw [sub A M t r (mark s) (mark r) c (by omega) h1.symm (by omega),
        sub A M s r (mark s) (mark r) c h2.symm h1.symm (by omega)]
      change (f ▷ r.eval A M) ≫
          (op A M t (mark s) (by omega) ⊗ₘ op A M r (mark r) h1.symm) ≫
          bin A M (mark s) (mark r) c (by omega) =
        (op A M s (mark s) h2.symm ⊗ₘ op A M r (mark r) h1.symm) ≫
          bin A M (mark s) (mark r) c (by omega)
      rw [whiskerRight_comp_tensorHom_assoc, ih]

end OMA.P_mo_449605

open OMA.P_mo_449605

theorem OMA.solution : type_of% @OMA.S_mo_449605.main := by
  intro C cat mon braid A monA commA M modM
  constructor
  · intro loc
    refine ⟨{ operation := op A M
              identity := ?_
              unit := rfl
              multiplication := ?_
              leftAction := ?_
              substitution := ?_
              equivariance := ?_ }⟩
    · intro c
      cases c <;> rfl
    · change op A M (.node (.leaf false) (.leaf false)) false rfl = _
      rw [sub A M (.leaf false) (.leaf false) false false false rfl rfl rfl]
      change (𝟙 A ⊗ₘ 𝟙 A) ≫ μ[A] = μ[A]
      simp
    · change op A M (.node (.leaf false) (.leaf true)) true rfl = _
      rw [sub A M (.leaf false) (.leaf true) false true true rfl rfl rfl]
      change (𝟙 A ⊗ₘ 𝟙 M) ≫ γ[A,M] = γ[A,M]
      simp
    · intro s t l r o hs ht h
      rw [sub A M s t l r o hs ht h, sub A M (.leaf l) (.leaf r) l r o rfl rfl h]
      cases l <;> cases r <;> simp only [op, TensorTree.eval, id_tensorHom_id, Category.id_comp]
    · exact equiv A M loc
  · rintro ⟨E⟩
    have h1 := E.equivariance (BraidMove.cross (.leaf false) (.leaf true)) true rfl rfl
    have h2 := E.equivariance (BraidMove.cross (.leaf true) (.leaf false)) true rfl rfl
    change (β_ A M).hom ≫ _ = _ at h1
    change (β_ M A).hom ≫ _ = _ at h2
    rw [E.leftAction] at h1 h2
    exact Eq.trans (congrArg (fun f : M ⊗ A ⟶ M => (β_ A M).hom ≫ f) h2) h1

