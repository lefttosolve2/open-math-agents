import OMAStatements.S_mo_508874
import Mathlib

-- Problem: mo-508874
-- Upstream: https://mathoverflow.net/questions/508874
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Sol508874
open OMA.S_mo_508874

theorem gcancel {α : Type} (add : α → α → α) (neg : α → α) (zero : α)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c)) (hz : ∀ a, add zero a = a)
    (hn : ∀ a, add (neg a) a = zero) {x y z : α} (h : add x y = add x z) : y = z := by
  have h2 := congrArg (add (neg x)) h
  rw [← hassoc, ← hassoc, hn, hz, hz] at h2
  exact h2

theorem gsub {α : Type} (add : α → α → α) (neg : α → α) (zero : α)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c)) (hcomm : ∀ a b, add a b = add b a)
    (hz : ∀ a, add zero a = a) (hn : ∀ a, add (neg a) a = zero) {a b : α} :
    add a (neg b) = zero ↔ a = b := by
  constructor
  · intro h
    have h2 : add (add a (neg b)) b = b := by rw [h, hz]
    rw [hassoc, hn, hcomm, hz] at h2
    exact h2
  · intro h
    subst h
    rw [hcomm, hn]

theorem ghom {α β : Type} (addA : α → α → α) (negA : α → α) (zeroA : α)
    (hzA : ∀ a, addA zeroA a = a) (hnA : ∀ a, addA (negA a) a = zeroA)
    (addB : β → β → β) (negB : β → β) (zeroB : β)
    (hassocB : ∀ a b c, addB (addB a b) c = addB a (addB b c)) (hcommB : ∀ a b, addB a b = addB b a)
    (hzB : ∀ a, addB zeroB a = a) (hnB : ∀ a, addB (negB a) a = zeroB)
    (f : α → β) (hf : ∀ x y, f (addA x y) = addB (f x) (f y)) :
    f zeroA = zeroB ∧ ∀ x, f (negA x) = negB (f x) := by
  have h0 : f zeroA = zeroB := by
    have h : addB (f zeroA) (f zeroA) = addB (f zeroA) zeroB := by
      rw [← hf, hzA, hcommB, hzB]
    exact gcancel addB negB zeroB hassocB hzB hnB h
  refine ⟨h0, fun x => ?_⟩
  have h : addB (f x) (f (negA x)) = addB (f x) (negB (f x)) := by
    rw [hcommB (f x) (f (negA x)), ← hf, hnA, h0, hcommB, hnB]
  exact gcancel addB negB zeroB hassocB hzB hnB h

theorem K_sub (K : CRing) {a b : K.carrier} : K.add a (K.neg b) = K.zero ↔ a = b :=
  gsub K.add K.neg K.zero K.add_assoc K.add_comm K.zero_add K.add_left_neg

theorem K_mul_zero (K : CRing) (a : K.carrier) : K.mul a K.zero = K.zero :=
  (ghom K.add K.neg K.zero K.zero_add K.add_left_neg K.add K.neg K.zero K.add_assoc K.add_comm
    K.zero_add K.add_left_neg (K.mul a) (K.left_distrib a)).1

theorem K_rdistrib (K : CRing) (a b c : K.carrier) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm (K.add a b) c, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

theorem hom_props {K : CRing} {M N : KMod K} (f : KModHom M N) :
    f.fn M.zero = N.zero ∧ ∀ x, f.fn (M.neg x) = N.neg (f.fn x) :=
  ghom M.add M.neg M.zero M.zero_add M.add_left_neg N.add N.neg N.zero N.add_assoc N.add_comm
    N.zero_add N.add_left_neg f.fn f.map_add

theorem hom_sub {K : CRing} {M N : KMod K} (f : KModHom M N) (a b : M.carrier) :
    f.fn (M.add a (M.neg b)) = N.add (f.fn a) (N.neg (f.fn b)) := by
  rw [f.map_add, (hom_props f).2]

section
variable {K : CRing} (D : DMCoarseChowData K)

theorem inter_left (β : D.A_stack_c.carrier) : D.interDeg D.A_stack_k.zero β = K.zero ∧
    ∀ α, D.interDeg (D.A_stack_k.neg α) β = K.neg (D.interDeg α β) :=
  ghom D.A_stack_k.add D.A_stack_k.neg D.A_stack_k.zero D.A_stack_k.zero_add D.A_stack_k.add_left_neg
    K.add K.neg K.zero K.add_assoc K.add_comm K.zero_add K.add_left_neg
    (fun α => D.interDeg α β) (fun x y => D.interDeg_add_left x y β)

theorem inter_right (α : D.A_stack_k.carrier) : D.interDeg α D.A_stack_c.zero = K.zero ∧
    ∀ β, D.interDeg α (D.A_stack_c.neg β) = K.neg (D.interDeg α β) :=
  ghom D.A_stack_c.add D.A_stack_c.neg D.A_stack_c.zero D.A_stack_c.zero_add D.A_stack_c.add_left_neg
    K.add K.neg K.zero K.add_assoc K.add_comm K.zero_add K.add_left_neg
    (fun β => D.interDeg α β) (fun x y => D.interDeg_add_right α x y)

theorem op_right (c : D.Op_coarse_k.carrier) : D.opDeg c D.A_coarse_k.zero = K.zero ∧
    ∀ x, D.opDeg c (D.A_coarse_k.neg x) = K.neg (D.opDeg c x) :=
  ghom D.A_coarse_k.add D.A_coarse_k.neg D.A_coarse_k.zero D.A_coarse_k.zero_add D.A_coarse_k.add_left_neg
    K.add K.neg K.zero K.add_assoc K.add_comm K.zero_add K.add_left_neg
    (fun x => D.opDeg c x) (fun x y => D.opDeg_add_right c x y)

theorem stackRel_iff (a b : D.A_stack_k.carrier) :
    StackNumRel D a b ↔ ∀ β, D.interDeg a β = D.interDeg b β := by
  unfold StackNumRel IsStackNumTriv
  refine forall_congr' (fun β => ?_)
  rw [D.interDeg_add_left, (inter_left D β).2]
  exact K_sub K

theorem compRel_iff (b1 b2 : D.A_stack_c.carrier) :
    CompNumRel D b1 b2 ↔ ∀ α, D.interDeg α b1 = D.interDeg α b2 := by
  unfold CompNumRel IsCompNumTriv
  refine forall_congr' (fun α => ?_)
  rw [D.interDeg_add_right, (inter_right D α).2]
  exact K_sub K

theorem coarseRel_iff (x1 x2 : D.A_coarse_k.carrier) :
    CoarseNumRel D x1 x2 ↔ ∀ c, D.opDeg c x1 = D.opDeg c x2 := by
  unfold CoarseNumRel IsCoarseNumTriv
  refine forall_congr' (fun c => ?_)
  rw [D.opDeg_add_right, (op_right D c).2]
  exact K_sub K

theorem key (α : D.A_stack_k.carrier) (c : D.Op_coarse_k.carrier) :
    D.opDeg c (D.piPush.toHom.fn α) = K.zero ↔ D.interDeg α (D.piPull.fn c) = K.zero := by
  rw [D.proj_formula]
  constructor
  · intro h
    have h2 := congrArg (K.mul D.degFactorInv) h
    rw [← K.mul_assoc, D.degFactor_inv, K.one_mul, K_mul_zero] at h2
    exact h2
  · intro h
    rw [h, K_mul_zero]

theorem keyAll (α : D.A_stack_k.carrier) :
    IsCoarseNumTriv D (D.piPush.toHom.fn α) ↔ ∀ c, D.interDeg α (D.piPull.fn c) = K.zero :=
  forall_congr' (key D α)

theorem pushRel {a b : D.A_stack_k.carrier} (h : StackNumRel D a b) :
    CoarseNumRel D (D.piPush.toHom.fn a) (D.piPush.toHom.fn b) := by
  unfold CoarseNumRel
  rw [← hom_sub D.piPush.toHom]
  exact (keyAll D _).2 (fun c => h (D.piPull.fn c))

theorem coarse_inv (hA : ∀ α, IsCoarseNumTriv D (D.piPush.toHom.fn α) → IsStackNumTriv D α)
    {x1 x2 : D.A_coarse_k.carrier} (h : CoarseNumRel D x1 x2) :
    ∀ β, D.interDeg (D.piPush.invHom.fn x1) β = D.interDeg (D.piPush.invHom.fn x2) β := by
  apply (stackRel_iff D _ _).1
  unfold StackNumRel
  apply hA
  rw [hom_sub D.piPush.toHom, D.piPush.right_inv, D.piPush.right_inv]
  exact h

def qMap : NInt D → NOp D :=
  Quot.lift (fun α => Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn α))
    (fun _ _ h => Quot.sound (pushRel D h))

def pairI : NInt D → NIntComp D → K.carrier := fun x y =>
  Quot.lift (fun α => Quot.lift (fun β => D.interDeg α β) (fun b1 b2 h => (compRel_iff D b1 b2).1 h α) y)
    (fun a1 a2 h => by
      obtain ⟨β, rfl⟩ := Quot.exists_rep y
      exact (stackRel_iff D a1 a2).1 h β) x

def pairO (hA : ∀ α, IsCoarseNumTriv D (D.piPush.toHom.fn α) → IsStackNumTriv D α) :
    NOp D → NIntComp D → K.carrier := fun x y =>
  Quot.lift (fun xc => Quot.lift (fun β => D.interDeg (D.piPush.invHom.fn xc) β)
      (fun b1 b2 h => (compRel_iff D b1 b2).1 h _) y)
    (fun x1 x2 h => by
      obtain ⟨β, rfl⟩ := Quot.exists_rep y
      exact coarse_inv D hA h β) x

theorem pairO_spec (hA : ∀ α, IsCoarseNumTriv D (D.piPush.toHom.fn α) → IsStackNumTriv D α) :
    ∀ α β, pairO D hA (Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn α))
      (Quot.mk (CompNumRel D) β) = D.interDeg α β := by
  intro α β
  show D.interDeg (D.piPush.invHom.fn (D.piPush.toHom.fn α)) β = _
  rw [D.piPush.left_inv]

theorem pairO_nd (hA : ∀ α, IsCoarseNumTriv D (D.piPush.toHom.fn α) → IsStackNumTriv D α) :
    ∀ x1 x2 : NOp D, (∀ y, pairO D hA x1 y = pairO D hA x2 y) → x1 = x2 := by
  intro x1 x2 h
  obtain ⟨a1, rfl⟩ := Quot.exists_rep x1
  obtain ⟨a2, rfl⟩ := Quot.exists_rep x2
  apply Quot.sound
  have h2 := pushRel D ((stackRel_iff D (D.piPush.invHom.fn a1) (D.piPush.invHom.fn a2)).2
    (fun β => h (Quot.mk (CompNumRel D) β)))
  rw [D.piPush.right_inv, D.piPush.right_inv] at h2
  exact h2

theorem part1 :
    (∀ α, IsStackNumTriv D α → IsCoarseNumTriv D (D.piPush.toHom.fn α)) ∧
       (∃ q : NInt D → NOp D,
          (∀ α, q (Quot.mk (StackNumRel D) α) = Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn α)) ∧
          (∀ y : NOp D, ∃ x : NInt D, q x = y)) ∧
       (∃ pairInt : NInt D → NIntComp D → K.carrier,
          (∀ α β, pairInt (Quot.mk (StackNumRel D) α) (Quot.mk (CompNumRel D) β) = D.interDeg α β) ∧
          (∀ x1 x2 : NInt D, (∀ y : NIntComp D, pairInt x1 y = pairInt x2 y) → x1 = x2) ∧
          (∀ y1 y2 : NIntComp D, (∀ x : NInt D, pairInt x y1 = pairInt x y2) → y1 = y2)) := by
  refine ⟨fun α h => (keyAll D α).2 (fun c => h (D.piPull.fn c)), ⟨qMap D, fun α => rfl, ?_⟩,
    ⟨pairI D, fun α β => rfl, ?_, ?_⟩⟩
  · intro y
    obtain ⟨x, rfl⟩ := Quot.exists_rep y
    refine ⟨Quot.mk (StackNumRel D) (D.piPush.invHom.fn x), ?_⟩
    show Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn (D.piPush.invHom.fn x)) = Quot.mk (CoarseNumRel D) x
    rw [D.piPush.right_inv]
  · intro x1 x2 h
    obtain ⟨a1, rfl⟩ := Quot.exists_rep x1
    obtain ⟨a2, rfl⟩ := Quot.exists_rep x2
    exact Quot.sound ((stackRel_iff D a1 a2).2 (fun β => h (Quot.mk (CompNumRel D) β)))
  · intro y1 y2 h
    obtain ⟨b1, rfl⟩ := Quot.exists_rep y1
    obtain ⟨b2, rfl⟩ := Quot.exists_rep y2
    exact Quot.sound ((compRel_iff D b1 b2).2 (fun α => h (Quot.mk (StackNumRel D) α)))

theorem part2 :
    ((∀ α, IsCoarseNumTriv D (D.piPush.toHom.fn α) → IsStackNumTriv D α) ↔
        (∃ pairOp : NOp D → NIntComp D → K.carrier,
           ∀ α β, pairOp (Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn α))
                         (Quot.mk (CompNumRel D) β) = D.interDeg α β)) ∧
       ((∀ α, IsCoarseNumTriv D (D.piPush.toHom.fn α) → IsStackNumTriv D α) ↔
        (∀ α, (∀ c, D.interDeg α (D.piPull.fn c) = K.zero) → IsStackNumTriv D α)) ∧
       ((∀ β : D.A_stack_c.carrier, ∃ c : D.Op_coarse_k.carrier, D.piPull.fn c = β) →
        ∀ α, IsCoarseNumTriv D (D.piPush.toHom.fn α) → IsStackNumTriv D α) := by
  refine ⟨⟨fun hA => ⟨pairO D hA, pairO_spec D hA⟩, ?_⟩,
    ⟨fun hA α hc => hA α ((keyAll D α).2 hc), fun hC α h => hC α ((keyAll D α).1 h)⟩, ?_⟩
  · rintro ⟨p, hp⟩ α h β
    have he : Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn α) =
        Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn D.A_stack_k.zero) := by
      apply Quot.sound
      apply (coarseRel_iff D _ _).2
      intro c
      rw [h c, (key D _ c).2 ((inter_left D _).1)]
    rw [← hp α β, he, hp]
    exact (inter_left D β).1
  · intro hs α h β
    obtain ⟨c, rfl⟩ := hs β
    exact (key D α c).1 (h c)

end

def selfMod (K : CRing) : KMod K where
  carrier := K.carrier
  zero := K.zero
  add := K.add
  neg := K.neg
  smul := K.mul
  add_assoc := K.add_assoc
  add_comm := K.add_comm
  zero_add := K.zero_add
  add_left_neg := K.add_left_neg
  one_smul := K.one_mul
  mul_smul := K.mul_assoc
  smul_add := K.left_distrib
  add_smul := fun r s x => K_rdistrib K r s x

def idHom (K : CRing) : KModHom (selfMod K) (selfMod K) where
  fn := fun x => x
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

def zeroHom (K : CRing) : KModHom (selfMod K) (selfMod K) where
  fn := fun _ => K.zero
  map_add := fun _ _ => (K.zero_add K.zero).symm
  map_smul := fun r _ => (K_mul_zero K r).symm

def idIso (K : CRing) : KModIso (selfMod K) (selfMod K) where
  toHom := idHom K
  invHom := idHom K
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem smul_right_aux (K : CRing) (r a b : K.carrier) : K.mul a (K.mul r b) = K.mul r (K.mul a b) := by
  rw [← K.mul_assoc, K.mul_comm a r, K.mul_assoc]

def D1 (K : CRing) : DMCoarseChowData K where
  A_stack_k := selfMod K
  A_stack_c := selfMod K
  A_coarse_k := selfMod K
  Op_coarse_k := selfMod K
  piPush := idIso K
  piPull := idHom K
  interDeg := K.mul
  interDeg_add_left := fun a1 a2 b => K_rdistrib K a1 a2 b
  interDeg_add_right := fun a b1 b2 => K.left_distrib a b1 b2
  interDeg_smul_left := fun r a b => K.mul_assoc r a b
  interDeg_smul_right := fun r a b => smul_right_aux K r a b
  opDeg := fun c x => K.mul x c
  opDeg_add_right := fun c x1 x2 => K_rdistrib K x1 x2 c
  degFactor := K.one
  degFactorInv := K.one
  degFactor_inv := K.one_mul K.one
  proj_formula := fun c α => (K.one_mul (K.mul α c)).symm

def D2 (K : CRing) : DMCoarseChowData K where
  A_stack_k := selfMod K
  A_stack_c := selfMod K
  A_coarse_k := selfMod K
  Op_coarse_k := selfMod K
  piPush := idIso K
  piPull := zeroHom K
  interDeg := K.mul
  interDeg_add_left := fun a1 a2 b => K_rdistrib K a1 a2 b
  interDeg_add_right := fun a b1 b2 => K.left_distrib a b1 b2
  interDeg_smul_left := fun r a b => K.mul_assoc r a b
  interDeg_smul_right := fun r a b => smul_right_aux K r a b
  opDeg := fun _ _ => K.zero
  opDeg_add_right := fun _ _ _ => (K.zero_add K.zero).symm
  degFactor := K.one
  degFactorInv := K.one
  degFactor_inv := K.one_mul K.one
  proj_formula := fun _ α =>
    ((congrArg (K.mul K.one) (K_mul_zero K α)).trans (K.one_mul K.zero)).symm

end OMA.Sol508874

open OMA.Sol508874 OMA.S_mo_508874 in
theorem OMA.solution : type_of% @OMA.S_mo_508874.main := by
  refine ⟨fun D => part1 D, fun D => part2 D, ?_, ?_⟩
  · have hA := (part2 (D1 f3Ring)).2.2 (fun β => ⟨β, rfl⟩)
    refine ⟨D1 f3Ring, fun α => ⟨hA α, (part1 (D1 f3Ring)).1 α⟩, ?_⟩
    refine ⟨pairO (D1 f3Ring) hA, pairO_spec (D1 f3Ring) hA, pairO_nd (D1 f3Ring) hA, ?_⟩
    refine ⟨Quot.mk (CoarseNumRel (D1 f3Ring)) f3Ring.one, Quot.mk (CompNumRel (D1 f3Ring)) f3Ring.one, ?_⟩
    show f3Ring.mul f3Ring.one f3Ring.one ≠ f3Ring.zero
    intro h
    exact absurd (congrArg Fin.val h) (by decide)
  · refine ⟨D2 f3Ring, ⟨f3Ring.one, fun _ => rfl, fun h => ?_⟩, fun hp => ?_⟩
    · have h1 : f3Ring.mul f3Ring.one f3Ring.one = f3Ring.zero := h f3Ring.one
      exact absurd (congrArg Fin.val h1) (by decide)
    · have hA := (part2 (D2 f3Ring)).1.2 hp
      have h1 : f3Ring.mul f3Ring.one f3Ring.one = f3Ring.zero := hA f3Ring.one (fun _ => rfl) f3Ring.one
      exact absurd (congrArg Fin.val h1) (by decide)
