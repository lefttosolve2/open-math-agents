import OMAStatements.S_mo_404824

namespace OMA.S_mo_404824

/-! ### Basic `CRing` / `RMod` / `CyclicGMod` Helpers -/

private theorem ring_add_zero (R : CRing) (a : R.carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem ring_add_right_neg (R : CRing) (a : R.carrier) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.add_left_neg]

private theorem ring_mul_one (R : CRing) (a : R.carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem ring_right_distrib (R : CRing) (a b c : R.carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

private theorem ring_mul_zero (R : CRing) (a : R.carrier) : R.mul a R.zero = R.zero := by
  have h1 : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
    rw [← R.left_distrib, R.zero_add]
  have h2 := congrArg (R.add (R.neg (R.mul a R.zero))) h1
  rw [← R.add_assoc, R.add_left_neg, R.zero_add] at h2
  exact h2

private theorem ring_zero_mul (R : CRing) (a : R.carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, ring_mul_zero]

private theorem ring_neg_mul (R : CRing) (a b : R.carrier) :
    R.mul (R.neg a) b = R.neg (R.mul a b) := by
  have h1 : R.add (R.mul (R.neg a) b) (R.mul a b) = R.zero := by
    rw [← ring_right_distrib, R.add_left_neg, ring_zero_mul]
  have h2 := congrArg (fun t => R.add t (R.neg (R.mul a b))) h1
  rw [R.add_assoc, ring_add_right_neg, ring_add_zero, R.zero_add] at h2
  exact h2

private theorem mod_add_zero {R : CRing} (M : RMod R) (x : M.carrier) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem mod_add_left_cancel {R : CRing} (M : RMod R) {x y z : M.carrier}
    (h : M.add x y = M.add x z) : y = z := by
  have h2 := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h2
  exact h2

private theorem mod_zero_smul {R : CRing} (M : RMod R) (x : M.carrier) :
    M.smul R.zero x = M.zero := by
  apply mod_add_left_cancel M (x := M.smul R.zero x)
  rw [← M.add_smul, R.zero_add, mod_add_zero]

private theorem mod_smul_zero {R : CRing} (M : RMod R) (c : R.carrier) :
    M.smul c M.zero = M.zero := by
  apply mod_add_left_cancel M (x := M.smul c M.zero)
  rw [← M.smul_add, M.zero_add, mod_add_zero]

private theorem hom_map_zero {R : CRing} {M N : RMod R} (f : RModHom M N) :
    f.fn M.zero = N.zero := by
  apply mod_add_left_cancel N (x := f.fn M.zero)
  rw [← f.map_add, M.zero_add, mod_add_zero]

private theorem gmod_act_zero {R : CRing} {r : Nat} {hr : 0 < r}
    (E : CyclicGMod R r hr) (a : Fin r) : E.act a E.mod.zero = E.mod.zero := by
  apply mod_add_left_cancel E.mod (x := E.act a E.mod.zero)
  rw [← E.act_add, E.mod.zero_add, mod_add_zero]

/-! ### Finite Sums in `RMod R` & Constructive Bijection Reindexing -/

private def modSumFin {R : CRing} (M : RMod R) : (k : Nat) → (Fin k → M.carrier) → M.carrier
  | 0, _ => M.zero
  | k + 1, f => M.add (modSumFin M k (fun t => f ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩))
                      (f ⟨k, Nat.lt_succ_self k⟩)

private theorem modSumFin_congr {R : CRing} (M : RMod R) :
    ∀ {k : Nat} (f g : Fin k → M.carrier),
      (∀ i, f i = g i) → modSumFin M k f = modSumFin M k g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
    simp only [modSumFin]
    rw [modSumFin_congr M _ _ (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
        h ⟨k, Nat.lt_succ_self k⟩]

private theorem modSumFin_zero {R : CRing} (M : RMod R) :
    ∀ (k : Nat), modSumFin M k (fun _ => M.zero) = M.zero
  | 0 => rfl
  | k + 1 => by
    simp only [modSumFin]
    rw [modSumFin_zero M k, M.zero_add]

private theorem modSumFin_add {R : CRing} (M : RMod R) :
    ∀ {k : Nat} (f g : Fin k → M.carrier),
      modSumFin M k (fun i => M.add (f i) (g i)) = M.add (modSumFin M k f) (modSumFin M k g)
  | 0, _, _ => by simp only [modSumFin, M.zero_add]
  | k + 1, f, g => by
    simp only [modSumFin]
    rw [modSumFin_add M (fun t => f ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩)
                        (fun t => g ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩)]
    rw [M.add_assoc, ← M.add_assoc (modSumFin M k _) (f _) (g _),
        M.add_comm (modSumFin M k _) (f _), M.add_assoc (f _), ← M.add_assoc]

private theorem modSumFin_const {R : CRing} (M : RMod R) (x : M.carrier) :
    ∀ (k : Nat), modSumFin M k (fun _ => x) = M.smul (natCast R k) x
  | 0 => by simp only [modSumFin, natCast, mod_zero_smul]
  | k + 1 => by
    simp only [modSumFin, natCast]
    rw [modSumFin_const M x k, M.add_smul, M.one_smul]

private theorem modSumFin_comm {R : CRing} (M : RMod R) :
    ∀ {k l : Nat} (f : Fin k → Fin l → M.carrier),
      modSumFin M k (fun i => modSumFin M l (fun j => f i j)) =
        modSumFin M l (fun j => modSumFin M k (fun i => f i j))
  | 0, l, _ => by
    simp only [modSumFin]
    exact (modSumFin_zero M l).symm
  | k + 1, l, f => by
    simp only [modSumFin]
    rw [modSumFin_comm M (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j),
        ← modSumFin_add M]

private theorem modSumFin_map_add {R : CRing} {M N : RMod R}
    (h : M.carrier → N.carrier)
    (hZero : h M.zero = N.zero)
    (hAdd : ∀ x y, h (M.add x y) = N.add (h x) (h y)) :
    ∀ {k : Nat} (f : Fin k → M.carrier),
      h (modSumFin M k f) = modSumFin N k (fun i => h (f i))
  | 0, _ => hZero
  | k + 1, f => by
    simp only [modSumFin]
    rw [hAdd, modSumFin_map_add h hZero hAdd]

private theorem modSumFin_single {R : CRing} (M : RMod R) :
    ∀ {k : Nat} (i : Fin k) (f : Fin k → M.carrier),
      modSumFin M k (fun j => if i.val = j.val then f j else M.zero) = f i
  | 0, i, _ => Fin.elim0 i
  | k + 1, i, f => by
    simp only [modSumFin]
    match Nat.decLt i.val k with
    | isTrue hlt =>
      have hne : i.val ≠ k := Nat.ne_of_lt hlt
      rw [if_neg hne, mod_add_zero]
      exact modSumFin_single M ⟨i.val, hlt⟩ (fun t => f ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩)
    | isFalse hnotlt =>
      have heq : i.val = k := Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.not_lt.mp hnotlt)
      have hzero : modSumFin M k (fun t => if i.val = t.val then f ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ else M.zero) = M.zero := by
        rw [modSumFin_congr M _ (fun _ => M.zero) (fun t => if_neg (by rw [heq]; exact Nat.ne_of_gt t.isLt))]
        exact modSumFin_zero M k
      rw [hzero, M.zero_add, if_pos heq]
      have hfin : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = i := Fin.ext heq.symm
      rw [hfin]

private theorem modSumFin_bijection {R : CRing} (M : RMod R) {k : Nat} (σ τ : Fin k → Fin k)
    (hστ : ∀ j, σ (τ j) = j) (hτσ : ∀ i, τ (σ i) = i) (f : Fin k → M.carrier) :
    modSumFin M k (fun i => f (σ i)) = modSumFin M k f := by
  have h1 : modSumFin M k (fun i => f (σ i)) =
      modSumFin M k (fun i => modSumFin M k (fun j => if (σ i).val = j.val then f j else M.zero)) := by
    apply modSumFin_congr
    intro i
    exact (modSumFin_single M (σ i) f).symm
  rw [h1, modSumFin_comm]
  apply modSumFin_congr
  intro j
  have h2 : modSumFin M k (fun i => if (σ i).val = j.val then f j else M.zero) =
      modSumFin M k (fun i => if (τ j).val = i.val then f j else M.zero) := by
    apply modSumFin_congr
    intro i
    match Nat.decEq (σ i).val j.val, Nat.decEq (τ j).val i.val with
    | isTrue hA, isTrue hB => rw [if_pos hA, if_pos hB]
    | isFalse hA, isFalse hB => rw [if_neg hA, if_neg hB]
    | isTrue hA, isFalse hB =>
      have hfin : σ i = j := Fin.ext hA
      have hcontra : τ j = i := by rw [← hfin, hτσ i]
      exact False.elim (hB (congrArg Fin.val hcontra))
    | isFalse hA, isTrue hB =>
      have hfin : τ j = i := Fin.ext hB
      have hcontra : σ i = j := by rw [← hfin, hστ j]
      exact False.elim (hA (congrArg Fin.val hcontra))
  rw [h2]
  exact modSumFin_single M (τ j) (fun _ => f j)

/-! ### Reynolds Projector & Exactness of `π_* = (-)^G` -/

private def reynolds {R : CRing} {r : Nat} {hr : 0 < r} (E : CyclicGMod R r hr)
    (invR : R.carrier) (x : E.mod.carrier) : E.mod.carrier :=
  E.mod.smul invR (modSumFin E.mod r (fun a => E.act a x))

private theorem fin_shift_inv {r : Nat} (b c : Fin r) :
    (b.val + ((r - b.val) + c.val) % r) % r = c.val := by
  have h1 : (b.val + ((r - b.val) + c.val) % r) % r = (b.val + ((r - b.val) + c.val)) % r := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1, ← Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt b.isLt), Nat.add_mod_left,
      Nat.mod_eq_of_lt c.isLt]

private theorem fin_shift_inv' {r : Nat} (b a : Fin r) :
    ((r - b.val) + (b.val + a.val) % r) % r = a.val := by
  have h1 : ((r - b.val) + (b.val + a.val) % r) % r = ((r - b.val) + (b.val + a.val)) % r := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1, ← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt b.isLt), Nat.add_mod_left,
      Nat.mod_eq_of_lt a.isLt]

private theorem reynolds_is_inv {R : CRing} {r : Nat} {hr : 0 < r} (E : CyclicGMod R r hr)
    (invR : R.carrier) (x : E.mod.carrier) (b : Fin r) :
    E.act b (reynolds E invR x) = reynolds E invR x := by
  simp only [reynolds]
  rw [E.act_smul, modSumFin_map_add (E.act b) (gmod_act_zero E b) (E.act_add b)]
  apply congrArg (E.mod.smul invR)
  have hEq : modSumFin E.mod r (fun a => E.act b (E.act a x)) =
      modSumFin E.mod r (fun a => E.act ⟨(b.val + a.val) % r, Nat.mod_lt _ hr⟩ x) := by
    apply modSumFin_congr
    intro a
    exact (E.add_act b a x).symm
  rw [hEq]
  exact modSumFin_bijection E.mod
    (fun a => ⟨(b.val + a.val) % r, Nat.mod_lt _ hr⟩)
    (fun c => ⟨((r - b.val) + c.val) % r, Nat.mod_lt _ hr⟩)
    (fun c => Fin.ext (fin_shift_inv b c))
    (fun a => Fin.ext (fin_shift_inv' b a))
    (fun c => E.act c x)

private theorem reynolds_of_inv {R : CRing} {r : Nat} {hr : 0 < r} (E : CyclicGMod R r hr)
    (invR : R.carrier) (hInv : R.mul invR (natCast R r) = R.one)
    (x : E.mod.carrier) (hx : ∀ a : Fin r, E.act a x = x) :
    reynolds E invR x = x := by
  simp only [reynolds]
  rw [modSumFin_congr E.mod _ (fun _ => x) hx, modSumFin_const, ← E.mod.mul_smul, hInv, E.mod.one_smul]

private theorem reynolds_nat {R : CRing} {r : Nat} {hr : 0 < r}
    {E1 E2 : CyclicGMod R r hr} (g : GModHom E1 E2) (invR : R.carrier) (x : E1.mod.carrier) :
    g.toHom.fn (reynolds E1 invR x) = reynolds E2 invR (g.toHom.fn x) := by
  simp only [reynolds]
  rw [g.toHom.map_smul, modSumFin_map_add g.toHom.fn (hom_map_zero g.toHom) g.toHom.map_add]
  apply congrArg (E2.mod.smul invR)
  apply modSumFin_congr
  intro a
  exact g.equiv a x

private theorem inv_exact {R : CRing} {r : Nat} {hr : 0 < r} (invR : R.carrier)
    (hInv : R.mul invR (natCast R r) = R.one)
    {E1 E2 E3 : CyclicGMod R r hr} (f : GModHom E1 E2) (g : GModHom E2 E3)
    (hEx : IsGShortExact f g) :
    IsShortExact (invMap f) (invMap g) := by
  rcases hEx with ⟨hfInj, hgSurj, hMid⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    exact Subtype.ext (hfInj x.val y.val (congrArg Subtype.val hxy))
  · intro z
    rcases hgSurj z.val with ⟨y, hy⟩
    refine ⟨⟨reynolds E2 invR y, reynolds_is_inv E2 invR y⟩, ?_⟩
    apply Subtype.ext
    change g.toHom.fn (reynolds E2 invR y) = z.val
    rw [reynolds_nat g invR y, hy, reynolds_of_inv E3 invR hInv z.val z.property]
  · intro y
    constructor
    · intro hy0
      have hg0 : g.toHom.fn y.val = E3.mod.zero := congrArg Subtype.val hy0
      rcases (hMid y.val).mp hg0 with ⟨x, hx⟩
      have hxInv : ∀ a : Fin r, E1.act a x = x := by
        intro a
        apply hfInj
        rw [f.equiv a x, hx, y.property a]
      exact ⟨⟨x, hxInv⟩, Subtype.ext hx⟩
    · rintro ⟨x, hx⟩
      apply Subtype.ext
      change g.toHom.fn y.val = E3.mod.zero
      exact (hMid y.val).mpr ⟨x.val, congrArg Subtype.val hx⟩

private def invIso {R : CRing} {r : Nat} {hr : 0 < r} {E1 E2 : CyclicGMod R r hr}
    (e : GModIso E1 E2) : RModIso (invSubmod E1) (invSubmod E2) where
  toHom := invMap e.toHom
  invHom := invMap e.invHom
  left_inv := fun x => Subtype.ext (e.left_inv x.val)
  right_inv := fun y => Subtype.ext (e.right_inv y.val)

private theorem k0GModRel_map_inv {R : CRing} {r : Nat} {hr : 0 < r} (invR : R.carrier)
    (hInv : R.mul invR (natCast R r) = R.one)
    {a b : List (CyclicGMod R r hr) × List (CyclicGMod R r hr)}
    (h : K0GModRel R r hr a b) :
    K0ModRel R (a.1.map invSubmod, a.2.map invSubmod) (b.1.map invSubmod, b.2.map invSubmod) := by
  induction h with
  | refl _ => exact K0ModRel.refl _
  | symm _ ih => exact K0ModRel.symm ih
  | trans _ _ ih1 ih2 => exact K0ModRel.trans ih1 ih2
  | add_congr _ _ ih1 ih2 =>
    simp only [List.map_append]
    exact K0ModRel.add_congr ih1 ih2
  | swap_pos E1 E2 => exact K0ModRel.swap_pos (invSubmod E1) (invSubmod E2)
  | cancel E => exact K0ModRel.cancel (invSubmod E)
  | iso e => exact K0ModRel.iso (invIso e)
  | exact f g hEx => exact K0ModRel.exact (invMap f) (invMap g) (inv_exact invR hInv f g hEx)

/-! ### Module Isomorphisms for `π^* M`, `p_* O_X = R[Z/r]`, and `L_ζ` -/

private def trivInvIso {R : CRing} (r : Nat) (hr : 0 < r) (M : RMod R) :
    RModIso (invSubmod (trivGMod r hr M)) M where
  toHom := { fn := fun x => x.val, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  invHom := { fn := fun x => ⟨x, fun _ => rfl⟩, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def regInvIso (R : CRing) (r : Nat) (hr : 0 < r) :
    RModIso (invSubmod (regGMod R r hr)) (baseRMod R) where
  toHom := {
    fn := fun v => v.val ⟨0, hr⟩
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  invHom := {
    fn := fun c => ⟨fun _ => c, fun _ => rfl⟩
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  left_inv := fun v => by
    apply Subtype.ext
    funext i
    have h0 : (0 + i.val) % r = i.val := by rw [Nat.zero_add, Nat.mod_eq_of_lt i.isLt]
    have hEq := congrFun (v.property i) ⟨0, hr⟩
    change v.val ⟨(0 + i.val) % r, Nat.mod_lt _ hr⟩ = v.val ⟨0, hr⟩ at hEq
    have hFin : (⟨(0 + i.val) % r, Nat.mod_lt _ hr⟩ : Fin r) = i := Fin.ext h0
    rw [hFin] at hEq
    exact hEq.symm
  right_inv := fun _ => rfl

private theorem k0Mod_zero_mod_eq_zero {R : CRing} (M : RMod R)
    (hZero : ∀ x : M.carrier, x = M.zero) :
    k0ModClass M = k0ModZero R := by
  let idH : RModHom M M := { fn := fun x => x, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  let zH : RModHom M M := { fn := fun _ => M.zero, map_add := fun _ _ => (M.zero_add M.zero).symm,
                            map_smul := fun c _ => (mod_smul_zero M c).symm }
  have hEx : IsShortExact idH zH :=
    ⟨fun _ _ h => h, fun z => ⟨M.zero, (hZero z).symm⟩, fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩⟩
  have h1 : K0ModRel R ([M], []) ([M, M], []) := K0ModRel.exact idH zH hEx
  have h2 : K0ModRel R ([M] ++ [], [] ++ [M]) ([M, M] ++ [], [] ++ [M]) :=
    K0ModRel.add_congr h1 (K0ModRel.refl ([], [M]))
  have h3 : K0ModRel R ([M], [M]) ([M, M], [M]) := h2
  have h4 : K0ModRel R ([M] ++ [M], [] ++ [M]) ([M] ++ [], [] ++ []) :=
    K0ModRel.add_congr (K0ModRel.refl ([M], [])) (K0ModRel.cancel M)
  have h5 : K0ModRel R ([M], []) ([], []) :=
    K0ModRel.trans (K0ModRel.symm h4) (K0ModRel.trans (K0ModRel.symm h3) (K0ModRel.cancel M))
  exact Quot.sound h5

private theorem twisted_inv_all_zero (R : CRing) (r : Nat) (hr : 0 < r)
    (ζ u : R.carrier) (hζ : powR R ζ r = R.one)
    (hUnit : R.mul u (R.add R.one (R.neg ζ)) = R.one)
    (x : (invSubmod (twistedLine R r hr ζ hζ)).carrier) :
    x = (invSubmod (twistedLine R r hr ζ hζ)).zero := by
  apply Subtype.ext
  let xv : R.carrier := x.val
  change xv = R.zero
  match Nat.decLt 1 r with
  | isTrue h1lt =>
    have hx1 := x.property ⟨1, h1lt⟩
    change R.mul (R.mul R.one ζ) xv = xv at hx1
    rw [R.one_mul] at hx1
    have hDiff : R.mul (R.add R.one (R.neg ζ)) xv = R.zero := by
      rw [ring_right_distrib, R.one_mul, ring_neg_mul, hx1, ring_add_right_neg]
    have hMul := congrArg (R.mul u) hDiff
    rw [← R.mul_assoc, hUnit, R.one_mul, ring_mul_zero] at hMul
    exact hMul
  | isFalse hNotLt =>
    have hr1 : r = 1 := Nat.le_antisymm (Nat.not_lt.mp hNotLt) hr
    subst hr1
    change R.mul R.one ζ = R.one at hζ
    rw [R.one_mul] at hζ
    rw [hζ, ring_add_right_neg, ring_mul_zero] at hUnit
    have hMul : R.mul R.zero xv = R.mul R.one xv := congrArg (fun t => R.mul t xv) hUnit
    rw [ring_zero_mul, R.one_mul] at hMul
    exact hMul.symm

theorem part123 (R : CRing) (r : Nat) (hr : 0 < r) (invR : R.carrier)
    (hInv : R.mul invR (natCast R r) = R.one) :
    (∀ {E1 E2 E3 : CyclicGMod R r hr} (f : GModHom E1 E2) (g : GModHom E2 E3),
       IsGShortExact f g → IsShortExact (invMap f) (invMap g)) ∧
    ∃ piPush : K0GMod R r hr → K0Mod R,
      (∀ x y, piPush (k0GAdd x y) = k0ModAdd (piPush x) (piPush y)) ∧
      (∀ E : CyclicGMod R r hr, piPush (k0GClass E) = k0ModClass (invSubmod E)) ∧
      (∀ M : RMod R, piPush (k0GClass (trivGMod r hr M)) = k0ModClass M) ∧
      (piPush (k0GClass (trivGMod r hr (baseRMod R))) = k0ModClass (baseRMod R)) ∧
      (piPush (k0GClass (regGMod R r hr)) = k0ModClass (baseRMod R)) ∧
      (piPush (k0GClass (trivGMod r hr (freeRMod R r))) = k0ModClass (freeRMod R r)) ∧
      (∀ (ζ u : R.carrier) (hζ : powR R ζ r = R.one),
         R.mul u (R.add R.one (R.neg ζ)) = R.one →
         piPush (k0GClass (twistedLine R r hr ζ hζ)) = k0ModZero R) := by
  refine ⟨fun f g hEx => inv_exact invR hInv f g hEx, ?_⟩
  let piPush : K0GMod R r hr → K0Mod R :=
    Quot.lift (fun a => Quot.mk (K0ModRel R) (a.1.map invSubmod, a.2.map invSubmod))
      (fun _ _ h => Quot.sound (k0GModRel_map_inv invR hInv h))
  refine ⟨piPush, ?_, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    refine Quot.ind (β := fun x => piPush (k0GAdd x y) = k0ModAdd (piPush x) (piPush y)) (fun a => ?_) x
    refine Quot.ind (β := fun y => piPush (k0GAdd (Quot.mk _ a) y) = k0ModAdd (piPush (Quot.mk _ a)) (piPush y)) (fun b => ?_) y
    change Quot.mk (K0ModRel R) ((a.1 ++ b.1).map invSubmod, (a.2 ++ b.2).map invSubmod) =
           Quot.mk (K0ModRel R) (a.1.map invSubmod ++ b.1.map invSubmod, a.2.map invSubmod ++ b.2.map invSubmod)
    rw [List.map_append, List.map_append]
  · intro M
    exact Quot.sound (K0ModRel.iso (trivInvIso r hr M))
  · exact Quot.sound (K0ModRel.iso (trivInvIso r hr (baseRMod R)))
  · exact Quot.sound (K0ModRel.iso (regInvIso R r hr))
  · exact Quot.sound (K0ModRel.iso (trivInvIso r hr (freeRMod R r)))
  · intro ζ u hζ hUnit
    exact k0Mod_zero_mod_eq_zero (invSubmod (twistedLine R r hr ζ hζ))
      (twisted_inv_all_zero R r hr ζ u hζ hUnit)

/-! ### Part 4: Concrete `Z/2`-Gerbe Splitting over `F_3` -/

private def f3Add (a b : Fin 3) : Fin 3 := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
private def f3Neg (a : Fin 3) : Fin 3 := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
private def f3Mul (a b : Fin 3) : Fin 3 := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩

theorem part4 :
    ∃ (h2 : 0 < 2) (hζ : powR f3Ring ⟨2, by decide⟩ 2 = f3Ring.one),
      k0GClass (regGMod f3Ring 2 h2) =
        k0GAdd (k0GClass (trivGMod 2 h2 (baseRMod f3Ring)))
               (k0GClass (twistedLine f3Ring 2 h2 ⟨2, by decide⟩ hζ)) := by
  have h2 : 0 < 2 := by decide
  have hζ : powR f3Ring ⟨2, by decide⟩ 2 = f3Ring.one := rfl
  let f : GModHom (trivGMod 2 h2 (baseRMod f3Ring)) (regGMod f3Ring 2 h2) := {
    toHom := {
      fn := fun c _ => c
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
    }
    equiv := fun _ _ => rfl
  }
  let g : GModHom (regGMod f3Ring 2 h2) (twistedLine f3Ring 2 h2 ⟨2, by decide⟩ hζ) := {
    toHom := {
      fn := fun v => f3Add (v ⟨0, h2⟩) (f3Neg (v ⟨1, by decide⟩))
      map_add := fun u v => by
        have h : ∀ a1 a2 b1 b2 : Fin 3,
            f3Add (f3Add a1 b1) (f3Neg (f3Add a2 b2)) =
            f3Add (f3Add a1 (f3Neg a2)) (f3Add b1 (f3Neg b2)) := by decide
        exact h (u ⟨0, h2⟩) (u ⟨1, by decide⟩) (v ⟨0, h2⟩) (v ⟨1, by decide⟩)
      map_smul := fun c v => by
        have h : ∀ c a1 a2 : Fin 3,
            f3Add (f3Mul c a1) (f3Neg (f3Mul c a2)) =
            f3Mul c (f3Add a1 (f3Neg a2)) := by decide
        exact h c (v ⟨0, h2⟩) (v ⟨1, by decide⟩)
    }
    equiv := fun a v => by
      rcases a with ⟨av, hav⟩
      match av with
      | 0 =>
        have h : ∀ a1 a2 : Fin 3,
            f3Add a1 (f3Neg a2) =
            f3Mul ⟨1, by decide⟩ (f3Add a1 (f3Neg a2)) := by decide
        exact h (v ⟨0, h2⟩) (v ⟨1, by decide⟩)
      | 1 =>
        have h : ∀ a1 a2 : Fin 3,
            f3Add a2 (f3Neg a1) =
            f3Mul (f3Mul ⟨1, by decide⟩ ⟨2, by decide⟩) (f3Add a1 (f3Neg a2)) := by decide
        dsimp only [regGMod, twistedLine, powR]
        exact h (v ⟨0, h2⟩) (v ⟨1, by decide⟩)
      | _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hav)))
  }
  have hEx : IsGShortExact f g := by
    refine ⟨?_, ?_, ?_⟩
    · intro x y hxy
      exact congrFun hxy ⟨0, h2⟩
    · intro z
      refine ⟨fun i => if i.val = 0 then z else ⟨0, by decide⟩, ?_⟩
      have h : ∀ x : Fin 3, f3Add x (f3Neg ⟨0, by decide⟩) = x := by decide
      exact h z
    · intro v
      constructor
      · intro hv0
        have hEq01 : v ⟨0, h2⟩ = v ⟨1, by decide⟩ := by
          have h : ∀ a1 a2 : Fin 3, f3Add a1 (f3Neg a2) = ⟨0, by decide⟩ → a1 = a2 := by decide
          exact h (v ⟨0, h2⟩) (v ⟨1, by decide⟩) hv0
        refine ⟨v ⟨0, h2⟩, funext (fun i => ?_)⟩
        rcases i with ⟨iv, hiv⟩
        match iv with
        | 0 => rfl
        | 1 => exact hEq01
        | _ + 2 => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hiv)))
      · rintro ⟨c, hc⟩
        rw [← hc]
        have h : ∀ c : Fin 3, f3Add c (f3Neg c) = ⟨0, by decide⟩ := by decide
        exact h c
  exact ⟨h2, hζ, Quot.sound (K0GModRel.exact f g hEx)⟩

end OMA.S_mo_404824

theorem OMA.solution : type_of% @OMA.S_mo_404824.main :=
  ⟨fun R r hr invR hInv => OMA.S_mo_404824.part123 R r hr invR hInv,
   OMA.S_mo_404824.part4⟩
