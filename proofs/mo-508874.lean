import OMAStatements.S_mo_508874
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_508874

namespace OMA.P508874

section Alg
variable {K : CRing}

theorem r_add_zero (a : K.carrier) : K.add a K.zero = a := by
  rw [K.add_comm]; exact K.zero_add a

theorem r_add_neg (a : K.carrier) : K.add a (K.neg a) = K.zero := by
  rw [K.add_comm]; exact K.add_left_neg a

theorem r_cancel {a b c : K.carrier} (h : K.add a b = K.add a c) : b = c := by
  have := congrArg (K.add (K.neg a)) h
  rwa [← K.add_assoc, ← K.add_assoc, K.add_left_neg, K.zero_add, K.zero_add] at this

theorem r_self {x : K.carrier} (h : K.add x x = x) : x = K.zero :=
  r_cancel (h.trans (r_add_zero x).symm)

theorem r_mul_zero (a : K.carrier) : K.mul a K.zero = K.zero :=
  r_self (by rw [← K.left_distrib, K.zero_add])

theorem r_sub_eq_zero {a b : K.carrier} : K.add a (K.neg b) = K.zero ↔ a = b := by
  constructor
  · intro h
    calc a = K.add a (K.add (K.neg b) b) := by rw [K.add_left_neg, r_add_zero]
      _ = b := by rw [← K.add_assoc, h, K.zero_add]
  · rintro rfl; exact r_add_neg a

theorem r_neg_unique {a b : K.carrier} (h : K.add a b = K.zero) : b = K.neg a :=
  r_cancel (h.trans (r_add_neg a).symm)

theorem m_add_zero {M : KMod K} (a : M.carrier) : M.add a M.zero = a := by
  rw [M.add_comm]; exact M.zero_add a

theorem m_add_neg {M : KMod K} (a : M.carrier) : M.add a (M.neg a) = M.zero := by
  rw [M.add_comm]; exact M.add_left_neg a

theorem m_cancel {M : KMod K} {a b c : M.carrier} (h : M.add a b = M.add a c) : b = c := by
  have := congrArg (M.add (M.neg a)) h
  rwa [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at this

theorem m_self {M : KMod K} {x : M.carrier} (h : M.add x x = x) : x = M.zero :=
  m_cancel (h.trans (m_add_zero x).symm)

theorem m_neg_unique {M : KMod K} {a b : M.carrier} (h : M.add a b = M.zero) : b = M.neg a :=
  m_cancel (h.trans (m_add_neg a).symm)

theorem m_neg_zero {M : KMod K} : M.neg M.zero = M.zero :=
  (m_neg_unique (M.zero_add M.zero)).symm

theorem h_zero {M N : KMod K} (f : KModHom M N) : f.fn M.zero = N.zero :=
  m_self (by rw [← f.map_add, M.zero_add])

theorem h_neg {M N : KMod K} (f : KModHom M N) (x : M.carrier) :
    f.fn (M.neg x) = N.neg (f.fn x) :=
  m_neg_unique (by rw [← f.map_add, m_add_neg, h_zero])

theorem af_zero {M : KMod K} (L : M.carrier → K.carrier)
    (hL : ∀ a b, L (M.add a b) = K.add (L a) (L b)) : L M.zero = K.zero :=
  r_self (by rw [← hL, M.zero_add])

theorem af_sub {M : KMod K} (L : M.carrier → K.carrier)
    (hL : ∀ a b, L (M.add a b) = K.add (L a) (L b)) (a b : M.carrier) :
    L (M.add a (M.neg b)) = K.zero ↔ L a = L b := by
  have hn : L (M.neg b) = K.neg (L b) :=
    r_neg_unique (by rw [← hL, m_add_neg, af_zero L hL])
  rw [hL, hn, r_sub_eq_zero]

end Alg

section Gen
variable {K : CRing} (D : DMCoarseChowData K)

theorem stack_rel_iff (a1 a2 : D.A_stack_k.carrier) :
    StackNumRel D a1 a2 ↔ ∀ β, D.interDeg a1 β = D.interDeg a2 β :=
  forall_congr' fun β => af_sub (fun α => D.interDeg α β) (fun a b => D.interDeg_add_left a b β) a1 a2

theorem comp_rel_iff (b1 b2 : D.A_stack_c.carrier) :
    CompNumRel D b1 b2 ↔ ∀ α, D.interDeg α b1 = D.interDeg α b2 :=
  forall_congr' fun α => af_sub (fun β => D.interDeg α β) (fun a b => D.interDeg_add_right α a b) b1 b2

theorem coarse_rel_iff (x1 x2 : D.A_coarse_k.carrier) :
    CoarseNumRel D x1 x2 ↔ ∀ c, D.opDeg c x1 = D.opDeg c x2 :=
  forall_congr' fun c => af_sub (fun x => D.opDeg c x) (fun a b => D.opDeg_add_right c a b) x1 x2

theorem inter_zero_left (β : D.A_stack_c.carrier) : D.interDeg D.A_stack_k.zero β = K.zero :=
  af_zero (fun α => D.interDeg α β) (fun a b => D.interDeg_add_left a b β)

theorem coarse_iff (α : D.A_stack_k.carrier) :
    IsCoarseNumTriv D (D.piPush.toHom.fn α) ↔ ∀ c, D.interDeg α (D.piPull.fn c) = K.zero := by
  refine forall_congr' fun c => ?_
  rw [D.proj_formula]
  constructor
  · intro h
    have := congrArg (K.mul D.degFactorInv) h
    rwa [← K.mul_assoc, D.degFactor_inv, K.one_mul, r_mul_zero] at this
  · intro h; rw [h, r_mul_zero]

theorem part1 :
    (∀ α, IsStackNumTriv D α → IsCoarseNumTriv D (D.piPush.toHom.fn α)) ∧
       (∃ q : NInt D → NOp D,
          (∀ α, q (Quot.mk (StackNumRel D) α) = Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn α)) ∧
          (∀ y : NOp D, ∃ x : NInt D, q x = y)) ∧
       (∃ pairInt : NInt D → NIntComp D → K.carrier,
          (∀ α β, pairInt (Quot.mk (StackNumRel D) α) (Quot.mk (CompNumRel D) β) = D.interDeg α β) ∧
          (∀ x1 x2 : NInt D, (∀ y : NIntComp D, pairInt x1 y = pairInt x2 y) → x1 = x2) ∧
          (∀ y1 y2 : NIntComp D, (∀ x : NInt D, pairInt x y1 = pairInt x y2) → y1 = y2)) := by
  refine ⟨fun α h => (coarse_iff D α).2 fun c => h _, ?_, ?_⟩
  · refine ⟨Quot.lift (fun α => Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn α)) ?_, fun α => rfl, ?_⟩
    · intro a1 a2 h
      apply Quot.sound
      rw [coarse_rel_iff]
      intro c
      rw [D.proj_formula, D.proj_formula, (stack_rel_iff D a1 a2).1 h]
    · intro y
      induction y using Quot.ind with
      | mk x =>
        exact ⟨Quot.mk _ (D.piPush.invHom.fn x), by
          show Quot.mk _ (D.piPush.toHom.fn (D.piPush.invHom.fn x)) = _
          rw [D.piPush.right_inv]⟩
  · refine ⟨Quot.lift₂ (fun α β => D.interDeg α β)
      (fun a b1 b2 h => (comp_rel_iff D b1 b2).1 h a)
      (fun a1 a2 b h => (stack_rel_iff D a1 a2).1 h b), fun α β => rfl, ?_, ?_⟩
    · intro x1 x2 h
      induction x1 using Quot.ind with
      | mk a1 =>
      induction x2 using Quot.ind with
      | mk a2 =>
        exact Quot.sound ((stack_rel_iff D a1 a2).2 fun β => h (Quot.mk _ β))
    · intro y1 y2 h
      induction y1 using Quot.ind with
      | mk b1 =>
      induction y2 using Quot.ind with
      | mk b2 =>
        exact Quot.sound ((comp_rel_iff D b1 b2).2 fun α => h (Quot.mk _ α))

theorem a_to_b (ha : ∀ α, IsCoarseNumTriv D (D.piPush.toHom.fn α) → IsStackNumTriv D α) :
    ∃ pairOp : NOp D → NIntComp D → K.carrier,
      ∀ α β, pairOp (Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn α))
                    (Quot.mk (CompNumRel D) β) = D.interDeg α β := by
  refine ⟨Quot.lift₂ (fun x β => D.interDeg (D.piPush.invHom.fn x) β)
      (fun a b1 b2 h => (comp_rel_iff D b1 b2).1 h _) ?_, ?_⟩
  · intro x1 x2 b h
    have hc := (coarse_rel_iff D x1 x2).1 h
    have hs : StackNumRel D (D.piPush.invHom.fn x1) (D.piPush.invHom.fn x2) := by
      apply ha
      intro c
      have hp : D.piPush.toHom.fn (D.A_stack_k.add (D.piPush.invHom.fn x1)
          (D.A_stack_k.neg (D.piPush.invHom.fn x2))) = D.A_coarse_k.add x1 (D.A_coarse_k.neg x2) := by
        rw [D.piPush.toHom.map_add, h_neg, D.piPush.right_inv, D.piPush.right_inv]
      rw [hp]
      exact (af_sub (fun x => D.opDeg c x) (fun a b => D.opDeg_add_right c a b) x1 x2).2 (hc c)
    exact (stack_rel_iff D _ _).1 hs b
  · intro α β
    show D.interDeg (D.piPush.invHom.fn (D.piPush.toHom.fn α)) β = _
    rw [D.piPush.left_inv]

theorem b_to_a (hb : ∃ pairOp : NOp D → NIntComp D → K.carrier,
      ∀ α β, pairOp (Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn α))
                    (Quot.mk (CompNumRel D) β) = D.interDeg α β) :
    ∀ α, IsCoarseNumTriv D (D.piPush.toHom.fn α) → IsStackNumTriv D α := by
  obtain ⟨p, hp⟩ := hb
  intro α hα β
  have hq : Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn α) =
      Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn D.A_stack_k.zero) := by
    apply Quot.sound
    show IsCoarseNumTriv D _
    rw [h_zero, m_neg_zero, m_add_zero]
    exact hα
  rw [← hp, hq, hp, inter_zero_left]

theorem part2 :
    ((∀ α, IsCoarseNumTriv D (D.piPush.toHom.fn α) → IsStackNumTriv D α) ↔
        (∃ pairOp : NOp D → NIntComp D → K.carrier,
           ∀ α β, pairOp (Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn α))
                         (Quot.mk (CompNumRel D) β) = D.interDeg α β)) ∧
       ((∀ α, IsCoarseNumTriv D (D.piPush.toHom.fn α) → IsStackNumTriv D α) ↔
        (∀ α, (∀ c, D.interDeg α (D.piPull.fn c) = K.zero) → IsStackNumTriv D α)) ∧
       ((∀ β : D.A_stack_c.carrier, ∃ c : D.Op_coarse_k.carrier, D.piPull.fn c = β) →
        ∀ α, IsCoarseNumTriv D (D.piPush.toHom.fn α) → IsStackNumTriv D α) := by
  refine ⟨⟨a_to_b D, b_to_a D⟩, ?_, ?_⟩
  · exact forall_congr' fun α => by rw [coarse_iff]
  · intro hs α hα β
    obtain ⟨c, rfl⟩ := hs β
    exact (coarse_iff D α).1 hα c

end Gen

section Conc

def two3 : Fin 3 := ⟨2, by decide⟩
def one3 : Fin 3 := ⟨1, by decide⟩


def f3Mod : KMod f3Ring where
  carrier := Fin 3
  zero := f3Ring.zero
  add := f3Ring.add
  neg := f3Ring.neg
  smul := f3Ring.mul
  add_assoc := by
    intro x y z; rcases x with ⟨_|_|_|x, hx⟩ <;> rcases y with ⟨_|_|_|y, hy⟩ <;> rcases z with ⟨_|_|_|z, hz⟩ <;>
      first | omega | (apply Fin.ext; simp [f3Ring, two3, one3])
  add_comm := by
    intro x y; rcases x with ⟨_|_|_|x, hx⟩ <;> rcases y with ⟨_|_|_|y, hy⟩ <;>
      first | omega | (apply Fin.ext; simp [f3Ring, two3, one3])
  zero_add := by
    intro x; rcases x with ⟨_|_|_|x, hx⟩ <;>
      first | omega | (apply Fin.ext; simp [f3Ring, two3, one3])
  add_left_neg := by
    intro x; rcases x with ⟨_|_|_|x, hx⟩ <;>
      first | omega | (apply Fin.ext; simp [f3Ring, two3, one3])
  one_smul := by
    intro x; rcases x with ⟨_|_|_|x, hx⟩ <;>
      first | omega | (apply Fin.ext; simp [f3Ring, two3, one3])
  mul_smul := by
    intro x y z; rcases x with ⟨_|_|_|x, hx⟩ <;> rcases y with ⟨_|_|_|y, hy⟩ <;> rcases z with ⟨_|_|_|z, hz⟩ <;>
      first | omega | (apply Fin.ext; simp [f3Ring, two3, one3])
  smul_add := by
    intro x y z; rcases x with ⟨_|_|_|x, hx⟩ <;> rcases y with ⟨_|_|_|y, hy⟩ <;> rcases z with ⟨_|_|_|z, hz⟩ <;>
      first | omega | (apply Fin.ext; simp [f3Ring, two3, one3])
  add_smul := by
    intro x y z; rcases x with ⟨_|_|_|x, hx⟩ <;> rcases y with ⟨_|_|_|y, hy⟩ <;> rcases z with ⟨_|_|_|z, hz⟩ <;>
      first | omega | (apply Fin.ext; simp [f3Ring, two3, one3])


def idH : KModHom f3Mod f3Mod where
  fn := fun x => x
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

def zeroH : KModHom f3Mod f3Mod where
  fn := fun _ => f3Ring.zero
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

def idI : KModIso f3Mod f3Mod where
  toHom := idH
  invHom := idH
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl


def dA : DMCoarseChowData f3Ring where
  A_stack_k := f3Mod
  A_stack_c := f3Mod
  A_coarse_k := f3Mod
  Op_coarse_k := f3Mod
  piPush := idI
  piPull := idH
  interDeg := f3Ring.mul
  interDeg_add_left := by
    intro x y z; rcases x with ⟨_|_|_|x, hx⟩ <;> rcases y with ⟨_|_|_|y, hy⟩ <;> rcases z with ⟨_|_|_|z, hz⟩ <;>
      first | omega | (apply Fin.ext; simp [f3Ring, f3Mod, two3, one3, idI, idH, zeroH])
  interDeg_add_right := by
    intro x y z; rcases x with ⟨_|_|_|x, hx⟩ <;> rcases y with ⟨_|_|_|y, hy⟩ <;> rcases z with ⟨_|_|_|z, hz⟩ <;>
      first | omega | (apply Fin.ext; simp [f3Ring, f3Mod, two3, one3, idI, idH, zeroH])
  interDeg_smul_left := by
    intro x y z; rcases x with ⟨_|_|_|x, hx⟩ <;> rcases y with ⟨_|_|_|y, hy⟩ <;> rcases z with ⟨_|_|_|z, hz⟩ <;>
      first | omega | (apply Fin.ext; simp [f3Ring, f3Mod, two3, one3, idI, idH, zeroH])
  interDeg_smul_right := by
    intro x y z; rcases x with ⟨_|_|_|x, hx⟩ <;> rcases y with ⟨_|_|_|y, hy⟩ <;> rcases z with ⟨_|_|_|z, hz⟩ <;>
      first | omega | (apply Fin.ext; simp [f3Ring, f3Mod, two3, one3, idI, idH, zeroH])
  opDeg := fun c x => f3Ring.mul two3 (f3Ring.mul x c)
  opDeg_add_right := by
    intro x y z; rcases x with ⟨_|_|_|x, hx⟩ <;> rcases y with ⟨_|_|_|y, hy⟩ <;> rcases z with ⟨_|_|_|z, hz⟩ <;>
      first | omega | (apply Fin.ext; simp [f3Ring, f3Mod, two3, one3, idI, idH, zeroH])
  degFactor := two3
  degFactorInv := two3
  degFactor_inv := by apply Fin.ext; simp [f3Ring, two3]
  proj_formula := by
    intro x y; rcases x with ⟨_|_|_|x, hx⟩ <;> rcases y with ⟨_|_|_|y, hy⟩ <;>
      first | omega | (apply Fin.ext; simp [f3Ring, f3Mod, two3, one3, idI, idH, zeroH])

def dB : DMCoarseChowData f3Ring where
  A_stack_k := f3Mod
  A_stack_c := f3Mod
  A_coarse_k := f3Mod
  Op_coarse_k := f3Mod
  piPush := idI
  piPull := zeroH
  interDeg := f3Ring.mul
  interDeg_add_left := by
    intro x y z; rcases x with ⟨_|_|_|x, hx⟩ <;> rcases y with ⟨_|_|_|y, hy⟩ <;> rcases z with ⟨_|_|_|z, hz⟩ <;>
      first | omega | (apply Fin.ext; simp [f3Ring, f3Mod, two3, one3, idI, idH, zeroH])
  interDeg_add_right := by
    intro x y z; rcases x with ⟨_|_|_|x, hx⟩ <;> rcases y with ⟨_|_|_|y, hy⟩ <;> rcases z with ⟨_|_|_|z, hz⟩ <;>
      first | omega | (apply Fin.ext; simp [f3Ring, f3Mod, two3, one3, idI, idH, zeroH])
  interDeg_smul_left := by
    intro x y z; rcases x with ⟨_|_|_|x, hx⟩ <;> rcases y with ⟨_|_|_|y, hy⟩ <;> rcases z with ⟨_|_|_|z, hz⟩ <;>
      first | omega | (apply Fin.ext; simp [f3Ring, f3Mod, two3, one3, idI, idH, zeroH])
  interDeg_smul_right := by
    intro x y z; rcases x with ⟨_|_|_|x, hx⟩ <;> rcases y with ⟨_|_|_|y, hy⟩ <;> rcases z with ⟨_|_|_|z, hz⟩ <;>
      first | omega | (apply Fin.ext; simp [f3Ring, f3Mod, two3, one3, idI, idH, zeroH])
  opDeg := fun _ _ => f3Ring.zero
  opDeg_add_right := by
    intro x y z; rcases x with ⟨_|_|_|x, hx⟩ <;> rcases y with ⟨_|_|_|y, hy⟩ <;> rcases z with ⟨_|_|_|z, hz⟩ <;>
      first | omega | (apply Fin.ext; simp [f3Ring, f3Mod, two3, one3, idI, idH, zeroH])
  degFactor := two3
  degFactorInv := two3
  degFactor_inv := by apply Fin.ext; simp [f3Ring, two3]
  proj_formula := by
    intro x y; rcases x with ⟨_|_|_|x, hx⟩ <;> rcases y with ⟨_|_|_|y, hy⟩ <;>
      first | omega | (apply Fin.ext; simp [f3Ring, f3Mod, two3, one3, idI, idH, zeroH])

theorem hsA (x1 x2 b : Fin 3)
    (h : ∀ c : Fin 3, f3Ring.mul two3 (f3Ring.mul x1 c) = f3Ring.mul two3 (f3Ring.mul x2 c)) :
    f3Ring.mul x1 b = f3Ring.mul x2 b := by
  have := h one3
  rcases x1 with ⟨_|_|_|x1, hx1⟩ <;> rcases x2 with ⟨_|_|_|x2, hx2⟩ <;> rcases b with ⟨_|_|_|b, hb⟩ <;>
    first | omega | (simp [f3Ring, two3, one3, Fin.ext_iff] at this ⊢)

theorem part3a : ∃ D : DMCoarseChowData f3Ring,
       (∀ α, IsCoarseNumTriv D (D.piPush.toHom.fn α) ↔ IsStackNumTriv D α) ∧
       (∃ pairOp : NOp D → NIntComp D → f3Ring.carrier,
          (∀ α β, pairOp (Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn α))
                         (Quot.mk (CompNumRel D) β) = D.interDeg α β) ∧
          (∀ x1 x2 : NOp D, (∀ y : NIntComp D, pairOp x1 y = pairOp x2 y) → x1 = x2) ∧
          (∃ x y, pairOp x y ≠ f3Ring.zero)) := by
  refine ⟨dA, fun α => ⟨(part2 dA).2.2 (fun β => ⟨β, rfl⟩) α, (part1 dA).1 α⟩, ?_⟩
  refine ⟨Quot.lift₂ (fun (x : Fin 3) (β : Fin 3) => f3Ring.mul x β)
      (fun a b1 b2 h => (comp_rel_iff dA b1 b2).1 h a)
      (fun a1 a2 b h => hsA a1 a2 b ((coarse_rel_iff dA a1 a2).1 h)), fun α β => rfl, ?_, ?_⟩
  · intro x1 x2 h
    induction x1 using Quot.ind with
    | mk a1 =>
    induction x2 using Quot.ind with
    | mk a2 =>
      refine Quot.sound ((coarse_rel_iff dA a1 a2).2 fun c => ?_)
      have := h (Quot.mk _ c)
      show f3Ring.mul two3 (f3Ring.mul a1 c) = f3Ring.mul two3 (f3Ring.mul a2 c)
      exact congrArg (f3Ring.mul two3) this
  · exact ⟨Quot.mk _ one3, Quot.mk _ one3, by simp [Fin.ext_iff, f3Ring, one3, Quot.lift₂, Quot.lift]⟩

theorem part3b : ∃ D : DMCoarseChowData f3Ring,
       (∃ α : D.A_stack_k.carrier,
          IsCoarseNumTriv D (D.piPush.toHom.fn α) ∧ ¬ IsStackNumTriv D α) ∧
       (¬ ∃ pairOp : NOp D → NIntComp D → f3Ring.carrier,
          ∀ α β, pairOp (Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn α))
                        (Quot.mk (CompNumRel D) β) = D.interDeg α β) := by
  have hc : IsCoarseNumTriv dB (dB.piPush.toHom.fn one3) := fun _ => rfl
  have hn : ¬ IsStackNumTriv dB one3 := fun h => absurd (h one3) (by simp [Fin.ext_iff, f3Ring, one3, dB])
  exact ⟨dB, ⟨one3, hc, hn⟩, fun hb => hn (b_to_a dB hb one3 hc)⟩

end Conc

end OMA.P508874

theorem OMA.solution : type_of% @OMA.S_mo_508874.main :=
  ⟨fun D => OMA.P508874.part1 D, fun D => OMA.P508874.part2 D, OMA.P508874.part3a,
    OMA.P508874.part3b⟩
