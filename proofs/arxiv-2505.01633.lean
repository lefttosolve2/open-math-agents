-- The independent equalities make these theorem groups elaborate sequentially.
import OMAStatements.S_arxiv_2505_01633
import Mathlib
namespace U4MapOrbitErase
open Equiv
def eraseAt {α : Type} [DecidableEq α] (f : Perm α) (a : α) : Perm α :=
  swap a (f a) * f
mutual
@[simp] theorem eraseAt_fixed {α : Type} [DecidableEq α] (f : Perm α) (a : α) :
    eraseAt f a a = a := by
  simp [eraseAt]
theorem aa:0=0:=rfl
end
mutual
theorem eraseAt_apply_other {α : Type} [DecidableEq α] (f : Perm α) (a x : α)
    (hx : x ≠ a) : eraseAt f a x = if f x = a then f a else f x := by
  by_cases hfx : f x = a
  · simp [eraseAt, hfx]
  · have hfa : f x ≠ f a := fun h => hx (f.injective h)
    simp [eraseAt, hfx, swap_apply_of_ne_of_ne hfx hfa]
theorem ab:0=0:=rfl
end
abbrev same_next {α : Type} (f : Perm α) (x : α) : f.SameCycle x (f x) :=
  Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ _)
mutual
theorem map_sameCycle {α β : Type} [Finite α] (f : Perm α) (g : Perm β)
    (s : α → β) (hs : ∀ x, g.SameCycle (s x) (s (f x)))
    {x y : α} (h : f.SameCycle x y) : g.SameCycle (s x) (s y) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact Perm.SameCycle.refl _ _
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact ih.trans (hs _)
theorem ac:0=0:=rfl
end
mutual
theorem erase_next_same {α : Type} [DecidableEq α] (f : Perm α) (a x : α) :
    f.SameCycle x (eraseAt f a x) := by
  by_cases hx : x = a
  · subst x
    simpa only [eraseAt_fixed] using Perm.SameCycle.refl f a
  · rw [eraseAt_apply_other f a x hx]
    split_ifs with hfx
    · have h := (same_next f x).trans (same_next f (f x))
      simpa only [hfx] using h
    · exact same_next f x
theorem ad:0=0:=rfl
end
mutual
theorem erase_sameCycle_to_original {α : Type} [Finite α] [DecidableEq α]
    (f : Perm α) (a : α) {x y : α} (h : (eraseAt f a).SameCycle x y) :
    f.SameCycle x y := by
  exact map_sameCycle (eraseAt f a) f id (erase_next_same f a) h
theorem ae:0=0:=rfl
end
def collapse {α : Type} [DecidableEq α] (f : Perm α) (a x : α) : α :=
  if x = a then f a else x
mutual
theorem collapse_next_same {α : Type} [DecidableEq α] (f : Perm α) (a : α)
    (ha : f a ≠ a) (x : α) :
    (eraseAt f a).SameCycle (collapse f a x) (collapse f a (f x)) := by
  by_cases hx : x = a
  · subst x
    simp only [collapse, if_pos rfl, if_neg ha]
    exact Perm.SameCycle.refl _ _
  · by_cases hfx : f x = a
    · have h := same_next (eraseAt f a) x
      rw [eraseAt_apply_other f a x hx, if_pos hfx] at h
      simpa only [collapse, if_neg hx, if_pos hfx] using h
    · have h := same_next (eraseAt f a) x
      rw [eraseAt_apply_other f a x hx, if_neg hfx] at h
      simpa only [collapse, if_neg hx, if_neg hfx] using h
theorem af:0=0:=rfl
end
mutual
theorem original_sameCycle_to_erase {α : Type} [Finite α] [DecidableEq α]
    (f : Perm α) (a : α) (ha : f a ≠ a) {x y : α} (hx : x ≠ a) (hy : y ≠ a)
    (h : f.SameCycle x y) : (eraseAt f a).SameCycle x y := by
  have hs := map_sameCycle f (eraseAt f a) (collapse f a) (collapse_next_same f a ha) h
  simpa only [collapse, if_neg hx, if_neg hy] using hs
theorem ag:0=0:=rfl
end
def eraseLabel {α : Type} [DecidableEq α] (f : Perm α) (a x : α) :
    Option (Quotient (Perm.SameCycle.setoid f)) :=
  if x = a then none else some (Quotient.mk _ x)
mutual
theorem eraseLabel_iff {α : Type} [Finite α] [DecidableEq α] (f : Perm α)
    (a : α) (ha : f a ≠ a) (x y : α) :
    (eraseAt f a).SameCycle x y ↔ eraseLabel f a x = eraseLabel f a y := by
  by_cases hx : x = a
  · subst x
    by_cases hy : y = a
    · subst y
      exact ⟨fun _ => rfl, fun _ => Perm.SameCycle.refl _ _⟩
    · simp [eraseLabel, hy]
      intro h
      exact hy (h.eq_of_left (eraseAt_fixed f a)).symm
  · by_cases hy : y = a
    · subst y
      simp [eraseLabel, hx]
      intro h
      exact hx (h.eq_of_right (eraseAt_fixed f a))
    · simp only [eraseLabel, if_neg hx, if_neg hy, Option.some.injEq]
      constructor
      · intro h
        exact Quotient.sound (erase_sameCycle_to_original f a h)
      · intro h
        exact original_sameCycle_to_erase f a ha hx hy (Quotient.exact h)
theorem ah:0=0:=rfl
end
noncomputable def eraseQuotient {α : Type} [Finite α] [DecidableEq α]
    (f : Perm α) (a : α) (ha : f a ≠ a) :
    Quotient (Perm.SameCycle.setoid (eraseAt f a)) ≃
      Option (Quotient (Perm.SameCycle.setoid f)) :=
  Equiv.ofBijective
    (Quotient.lift (eraseLabel f a) (fun x y h => (eraseLabel_iff f a ha x y).mp h)) (by
      constructor
      · intro q r h
        induction q using Quotient.inductionOn with
        | h x =>
          induction r using Quotient.inductionOn with
          | h y => exact Quotient.sound ((eraseLabel_iff f a ha x y).mpr h)
      · intro q
        cases q with
        | none => exact ⟨Quotient.mk _ a, by simp [eraseLabel]⟩
        | some q =>
          induction q using Quotient.inductionOn with
          | h x =>
            by_cases hx : x = a
            · subst x
              refine ⟨Quotient.mk _ (f a), ?_⟩
              change eraseLabel f a (f a) = some (Quotient.mk _ a)
              rw [eraseLabel, if_neg ha]
              exact congrArg some (Quotient.sound (same_next f a).symm)
            · exact ⟨Quotient.mk _ x, by simp [eraseLabel, hx]⟩)
mutual
theorem erase_numCycles {α : Type} [Finite α] [DecidableEq α]
    (f : Perm α) (a : α) (ha : f a ≠ a) :
    Nat.card (Quot (eraseAt f a).SameCycle) = Nat.card (Quot f.SameCycle) + 1 := by
  letI : Fintype (Quotient (Perm.SameCycle.setoid f)) := Fintype.ofFinite _
  change Nat.card (Quotient (Perm.SameCycle.setoid (eraseAt f a))) =
    Nat.card (Quotient (Perm.SameCycle.setoid f)) + 1
  calc
    _ = Nat.card (Option (Quotient (Perm.SameCycle.setoid f))) :=
      Nat.card_congr (eraseQuotient f a ha)
    _ = _ := by simp only [Nat.card_eq_fintype_card, Fintype.card_option]
theorem ai:0=0:=rfl
end
mutual
theorem eraseAt_commute {α : Type} [DecidableEq α] (f : Perm α) (a b : α)
    (hab : a ≠ b) : eraseAt (eraseAt f a) b = eraseAt (eraseAt f b) a := by
  ext x
  by_cases hxa : x = a
  · subst x
    rw [eraseAt_apply_other (eraseAt f a) b a hab, eraseAt_fixed,
      if_neg hab, eraseAt_fixed]
  · by_cases hxb : x = b
    · subst x
      rw [eraseAt_fixed, eraseAt_apply_other (eraseAt f b) a b hab.symm,
        eraseAt_fixed, if_neg hab.symm]
    · simp only [eraseAt_apply_other (eraseAt f a) b x hxb,
        eraseAt_apply_other (eraseAt f b) a x hxa,
        eraseAt_apply_other f a x hxa, eraseAt_apply_other f b x hxb,
        eraseAt_apply_other f a b hab.symm, eraseAt_apply_other f b a hab]
      by_cases hfxa : f x = a
      · have hfb : f b ≠ a := fun h => hxb (f.injective (hfxa.trans h.symm))
        simp [hfxa, hfb, hab, hab.symm]
      · by_cases hfxb : f x = b
        · have hfa : f a ≠ b := fun h => hxa (f.injective (hfxb.trans h.symm))
          simp [hfxa, hfxb, hfa, hab, hab.symm]
        · simp [hfxa, hfxb]
theorem aj:0=0:=rfl
end
mutual
theorem eraseAt_commute_all {α : Type} [DecidableEq α] (f : Perm α) (a b : α) :
    eraseAt (eraseAt f a) b = eraseAt (eraseAt f b) a := by
  by_cases h : a = b
  · subst b
    rfl
  · exact eraseAt_commute f a b h
theorem ak:0=0:=rfl
end
instance eraseAt_rightCommutative {α : Type} [DecidableEq α] :
    RightCommutative (@eraseAt α _) where
  right_comm := eraseAt_commute_all
noncomputable def eraseSet {α : Type} [DecidableEq α] (f : Perm α) (S : Finset α) : Perm α :=
  S.toList.foldl eraseAt f
mutual
@[simp] theorem eraseSet_empty {α : Type} [DecidableEq α] (f : Perm α) :
    eraseSet f ∅ = f := by simp [eraseSet]
theorem al:0=0:=rfl
end
end U4MapOrbitErase
namespace U4MapMatching
open Equiv
structure Matching (α : Type) where
  toFun : α → α
  involutive : Function.Involutive toFun
  noFixed : ∀ x, toFun x ≠ x
instance {α : Type} : CoeFun (Matching α) (fun _ => α → α) := ⟨Matching.toFun⟩
mutual
theorem ext {α : Type} {M N : Matching α} (h : ∀ x, M x = N x) : M = N := by
  cases M with
  | mk f hi hf =>
    cases N with
    | mk g hj hg =>
      have he : f = g := funext h
      subst g
      rfl
theorem aa:0=0:=rfl
end
def toPerm {α : Type} (M : Matching α) : Perm α where
  toFun := M.toFun
  invFun := M.toFun
  left_inv := M.involutive
  right_inv := M.involutive
def ofPerm {α : Type} (p : Perm α) (hi : Function.Involutive p)
    (hf : ∀ x, p x ≠ x) : Matching α := ⟨p, hi, hf⟩
def permEquiv {α : Type} : Matching α ≃
    {p : Perm α // Function.Involutive p ∧ ∀ x, p x ≠ x} where
  toFun M := ⟨toPerm M, M.involutive, M.noFixed⟩
  invFun p := ofPerm p p.2.1 p.2.2
  left_inv M := ext fun _ => rfl
  right_inv p := Subtype.ext (Equiv.ext fun _ => rfl)
abbrev Remaining {α : Type} (a b : α) := {x : α // x ≠ a ∧ x ≠ b}
mutual
theorem partner_reverse {α : Type} (M : Matching α) {a b : α} (h : M a = b) : M b = a := by
  simpa only [h] using M.involutive a
theorem ab:0=0:=rfl
end
mutual
theorem remaining_closed {α : Type} (M : Matching α) {a b : α}
    (h : M a = b) (x : Remaining a b) : M x ≠ a ∧ M x ≠ b := by
  constructor
  · intro hx
    have he : x.val = b := (M.involutive x.val).symm.trans ((congrArg M.toFun hx).trans h)
    exact x.2.2 he
  · intro hx
    have he : x.val = a := (M.involutive x.val).symm.trans
      ((congrArg M.toFun hx).trans (partner_reverse M h))
    exact x.2.1 he
theorem ac:0=0:=rfl
end
def restrict {α : Type} (M : Matching α) {a b : α} (h : M a = b) :
    Matching (Remaining a b) where
  toFun x := ⟨M x, remaining_closed M h x⟩
  involutive x := Subtype.ext (M.involutive x.val)
  noFixed x hx := M.noFixed x.val (congrArg Subtype.val hx)
def extendFun {α : Type} [DecidableEq α] {a b : α} (M : Matching (Remaining a b))
    (x : α) : α :=
  if hxa : x = a then b else if hxb : x = b then a else (M ⟨x, hxa, hxb⟩).val
mutual
theorem extendFun_a {α : Type} [DecidableEq α] {a b : α}
    (M : Matching (Remaining a b)) : extendFun M a = b := by simp [extendFun]
theorem ad:0=0:=rfl
end
mutual
theorem extendFun_b {α : Type} [DecidableEq α] {a b : α}
    (M : Matching (Remaining a b)) (hab : a ≠ b) : extendFun M b = a := by
  simp [extendFun, hab.symm]
theorem ae:0=0:=rfl
end
mutual
theorem extendFun_out {α : Type} [DecidableEq α] {a b : α}
    (M : Matching (Remaining a b)) (x : α) (hx : x ≠ a ∧ x ≠ b) :
    extendFun M x = (M ⟨x, hx⟩).val := by
  simp only [extendFun, dif_neg hx.1, dif_neg hx.2]
theorem af:0=0:=rfl
end
def extend {α : Type} [DecidableEq α] {a b : α} (M : Matching (Remaining a b))
    (hab : a ≠ b) : Matching α where
  toFun := extendFun M
  involutive x := by
    by_cases hxa : x = a
    · subst x
      rw [extendFun_a, extendFun_b M hab]
    · by_cases hxb : x = b
      · subst x
        rw [extendFun_b M hab, extendFun_a]
      · let z : Remaining a b := ⟨x, hxa, hxb⟩
        rw [extendFun_out M x ⟨hxa, hxb⟩, extendFun_out M (M z).val (M z).2]
        exact congrArg Subtype.val (M.involutive z)
  noFixed x := by
    by_cases hxa : x = a
    · subst x
      rw [extendFun_a]
      exact hab.symm
    · by_cases hxb : x = b
      · subst x
        rw [extendFun_b M hab]
        exact hab
      · rw [extendFun_out M x ⟨hxa, hxb⟩]
        intro h
        exact M.noFixed ⟨x, hxa, hxb⟩ (Subtype.ext h)
mutual
theorem restrict_extend {α : Type} [DecidableEq α] {a b : α}
    (M : Matching (Remaining a b)) (hab : a ≠ b) :
    restrict (extend M hab) (extendFun_a M) = M := by
  apply ext
  intro x
  apply Subtype.ext
  exact extendFun_out M x.val x.2
theorem ag:0=0:=rfl
end
mutual
theorem extend_restrict {α : Type} [DecidableEq α] (M : Matching α) {a b : α}
    (h : M a = b) (hab : a ≠ b) : extend (restrict M h) hab = M := by
  apply ext
  intro x
  by_cases hxa : x = a
  · subst x
    exact (extendFun_a (restrict M h)).trans h.symm
  · by_cases hxb : x = b
    · subst x
      exact (extendFun_b (restrict M h) hab).trans (partner_reverse M h).symm
    · change extendFun (restrict M h) x = M x
      rw [extendFun_out _ x ⟨hxa, hxb⟩]
      rfl
theorem ah:0=0:=rfl
end
def removePairEquiv {α : Type} [DecidableEq α] (a b : α) (hab : a ≠ b) :
    {M : Matching α // M a = b} ≃ Matching (Remaining a b) where
  toFun M := restrict M M.2
  invFun N := ⟨extend N hab, extendFun_a N⟩
  left_inv M := Subtype.ext (extend_restrict M M.2 hab)
  right_inv N := restrict_extend N hab
end U4MapMatching
namespace U4MapMatching
instance instFiniteMatching {α : Type} [Finite α] : Finite (Matching α) := by
  classical
  letI : Fintype α := Fintype.ofFinite α
  apply Finite.of_injective (fun M : Matching α => M.toFun)
  intro M N h
  exact U4MapMatching.ext (fun x => congrFun h x)
end U4MapMatching
namespace U4MapContraction
open Equiv U4MapOrbitErase
variable {α : Type} [DecidableEq α]
def contractedRotation (rot : Perm α) (a b : α) : Perm α :=
  eraseAt (eraseAt (rot * swap a b) a) b
mutual
theorem contraction_face (rot pair : Perm α) (a b : α)
    (hp : pair a = b) (hq : pair b = a) :
    contractedRotation rot a b * eraseAt pair a =
      eraseAt (eraseAt (rot * pair) a) b := by
  have h1 : (rot * swap a b) a = rot b := by simp only [Perm.mul_apply, swap_apply_left]
  have h2 : (rot * swap a b) b = rot a := by simp only [Perm.mul_apply, swap_apply_right]
  have h3 : (rot * pair) a = rot b := by simp only [Perm.mul_apply, hp]
  have h4 : (rot * pair) b = rot a := by simp only [Perm.mul_apply, hq]
  unfold contractedRotation eraseAt
  simp only [Perm.mul_apply, h1, h2, h3, h4, hp, hq,
    swap_apply_left, swap_apply_right]
  simp only [mul_assoc]
  rw [← mul_assoc (swap a b) (swap a b) pair, Equiv.swap_mul_self, one_mul]
theorem aa:0=0:=rfl
end
end U4MapContraction
namespace U4MapInactiveCycles
open Equiv
variable {α : Type} [DecidableEq α]
mutual
theorem not_mem_iff (f : Perm α) (S : Finset α) (hf : ∀ x ∈ S, f x = x) (x : α) :
    f x ∉ S ↔ x ∉ S := by
  constructor
  · intro hx hmem
    exact hx (by rw [hf x hmem]; exact hmem)
  · intro hx hmem
    have hff : f (f x) = f x := hf (f x) hmem
    have hfx : f x = x := f.injective hff
    exact hx (hfx ▸ hmem)
theorem aa:0=0:=rfl
end
def outsidePerm (f : Perm α) (S : Finset α) (hf : ∀ x ∈ S, f x = x) :
    Perm {x : α // x ∉ S} := f.subtypePerm (not_mem_iff f S hf)
def tag (f : Perm α) (S : Finset α) (hf : ∀ x ∈ S, f x = x) (x : α) :
    S ⊕ Quotient (Perm.SameCycle.setoid (outsidePerm f S hf)) :=
  if hx : x ∈ S then Sum.inl ⟨x, hx⟩ else Sum.inr (Quotient.mk _ ⟨x, hx⟩)
mutual
theorem tag_iff (f : Perm α) (S : Finset α) (hf : ∀ x ∈ S, f x = x) (x y : α) :
    f.SameCycle x y ↔ tag f S hf x = tag f S hf y := by
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · simp only [tag, dif_pos hx, dif_pos hy, Sum.inl.injEq, Subtype.mk.injEq]
      exact ⟨fun h => h.eq_of_left (hf x hx), fun h => by subst y; exact .refl _ _⟩
    · simp only [tag, dif_pos hx, dif_neg hy, Sum.inl_ne_inr, iff_false]
      intro h
      exact hy ((h.eq_of_left (hf x hx)) ▸ hx)
  · by_cases hy : y ∈ S
    · simp only [tag, dif_neg hx, dif_pos hy, Sum.inr_ne_inl, iff_false]
      intro h
      exact hx ((h.eq_of_right (hf y hy)).symm ▸ hy)
    · simp only [tag, dif_neg hx, dif_neg hy, Sum.inr.injEq]
      constructor
      · intro h
        apply Quotient.sound
        exact (Perm.sameCycle_subtypePerm).mpr h
      · intro h
        exact (Perm.sameCycle_subtypePerm).mp (Quotient.exact h)
theorem ab:0=0:=rfl
end
noncomputable def cyclesSplitEquiv (f : Perm α) (S : Finset α)
    (hf : ∀ x ∈ S, f x = x) :
    Quotient (Perm.SameCycle.setoid f) ≃
      S ⊕ Quotient (Perm.SameCycle.setoid (outsidePerm f S hf)) :=
  Equiv.ofBijective
    (Quotient.lift (tag f S hf) (fun x y h => (tag_iff f S hf x y).mp h)) (by
      constructor
      · intro q r h
        induction q using Quotient.inductionOn with
        | h x =>
          induction r using Quotient.inductionOn with
          | h y => exact Quotient.sound ((tag_iff f S hf x y).mpr h)
      · intro q
        cases q with
        | inl x => exact ⟨Quotient.mk _ x.val, by simp [tag, x.2]⟩
        | inr q =>
          induction q using Quotient.inductionOn with
          | h x => exact ⟨Quotient.mk _ x.val, by simp [tag, x.2]⟩)
mutual
theorem numCycles_split [Finite α] (f : Perm α) (S : Finset α)
    (hf : ∀ x ∈ S, f x = x) :
    Nat.card (Quot f.SameCycle) = S.card +
      Nat.card (Quot (outsidePerm f S hf).SameCycle) := by
  change Nat.card (Quotient (Perm.SameCycle.setoid f)) = S.card +
    Nat.card (Quotient (Perm.SameCycle.setoid (outsidePerm f S hf)))
  rw [Nat.card_congr (cyclesSplitEquiv f S hf), Nat.card_sum]
  simp
theorem ac:0=0:=rfl
end
end U4MapInactiveCycles
namespace U4MapRelabel
open Equiv
variable {α β : Type} [Finite α] [Finite β]
mutual
theorem pow_intertwine (e : α ≃ β) (f : Perm α) (g : Perm β)
    (h : ∀ x, e (f x) = g (e x)) (n : ℕ) (x : α) : e ((f ^ n) x) = (g ^ n) (e x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pow_succ', Perm.mul_apply, h, ih]
theorem aa:0=0:=rfl
end
mutual
theorem inverse_intertwine (e : α ≃ β) (f : Perm α) (g : Perm β)
    (h : ∀ x, e (f x) = g (e x)) (y : β) : e.symm (g y) = f (e.symm y) := by
  apply e.injective
  simpa only [Equiv.apply_symm_apply] using (h (e.symm y)).symm
theorem ab:0=0:=rfl
end
mutual
theorem sameCycle_iff (e : α ≃ β) (f : Perm α) (g : Perm β)
    (h : ∀ x, e (f x) = g (e x)) (x y : α) :
    f.SameCycle x y ↔ g.SameCycle (e x) (e y) := by
  constructor
  · intro hxy
    obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
    exact ⟨(n : ℤ), by simpa only [zpow_natCast, ← pow_intertwine e f g h n x, hn]⟩
  · intro hxy
    obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
    have hp := pow_intertwine e.symm g f (inverse_intertwine e f g h) n (e x)
    exact ⟨(n : ℤ), by
      simpa only [zpow_natCast, hn, Equiv.symm_apply_apply] using hp.symm⟩
theorem ac:0=0:=rfl
end
noncomputable def cycleEquiv (e : α ≃ β) (f : Perm α) (g : Perm β)
    (h : ∀ x, e (f x) = g (e x)) :
    Quotient (Perm.SameCycle.setoid f) ≃ Quotient (Perm.SameCycle.setoid g) :=
  Equiv.ofBijective
    (Quotient.map e (fun x y hxy => (sameCycle_iff e f g h x y).mp hxy)) (by
      constructor
      · intro q r hqr
        induction q using Quotient.inductionOn with
        | h x =>
          induction r using Quotient.inductionOn with
          | h y => exact Quotient.sound ((sameCycle_iff e f g h x y).mpr (Quotient.exact hqr))
      · intro q
        induction q using Quotient.inductionOn with
        | h y => exact ⟨Quotient.mk _ (e.symm y), by simp⟩)
abbrev numCycles_eq (e : α ≃ β) (f : Perm α) (g : Perm β)
    (h : ∀ x, e (f x) = g (e x)) :
    Nat.card (Quot f.SameCycle) = Nat.card (Quot g.SameCycle) :=
  Nat.card_congr (cycleEquiv e f g h)
end U4MapRelabel
namespace U4MapContractionRemain
open Equiv U4MapOrbitErase U4MapContraction U4MapMatching
variable {α : Type} [DecidableEq α]
mutual
theorem contracted_fixed_left (rot : Perm α) (a b : α) :
    contractedRotation rot a b a = a := by
  rw [contractedRotation, eraseAt_commute_all, eraseAt_fixed]
theorem aa:0=0:=rfl
end
mutual
theorem contracted_fixed_right (rot : Perm α) (a b : α) :
    contractedRotation rot a b b = b := by
  exact eraseAt_fixed _ _
theorem ab:0=0:=rfl
end
mutual
theorem remaining_stable (f : Perm α) (a b : α)
    (ha : f a = a) (hb : f b = b) (x : α) :
    (f x ≠ a ∧ f x ≠ b) ↔ (x ≠ a ∧ x ≠ b) := by
  constructor
  · rintro ⟨hxa, hxb⟩
    constructor
    · intro h; exact hxa (h ▸ ha)
    · intro h; exact hxb (h ▸ hb)
  · rintro ⟨hxa, hxb⟩
    constructor
    · intro h; exact hxa (f.injective (h.trans ha.symm))
    · intro h; exact hxb (f.injective (h.trans hb.symm))
theorem ac:0=0:=rfl
end
def remainingRotation (rot : Perm α) (a b : α) : Perm (Remaining a b) :=
  (contractedRotation rot a b).subtypePerm
    (remaining_stable _ a b (contracted_fixed_left rot a b) (contracted_fixed_right rot a b))
abbrev remainingRotation_val (rot : Perm α) (a b : α) (x : Remaining a b) :
    (remainingRotation rot a b x).val = contractedRotation rot a b x.val := rfl
mutual
theorem contracted_apply (rot : Perm α) (a b x : α) (hab : a ≠ b)
    (hxa : x ≠ a) (hxb : x ≠ b) (hra : rot a ≠ a) (hrb : rot b ≠ b) :
    contractedRotation rot a b x =
      if rot x = a then rot b else if rot x = b then rot a else rot x := by
  have hsx : swap a b x = x := swap_apply_of_ne_of_ne hxa hxb
  have hfa : (rot * swap a b) a = rot b := by simp only [Perm.mul_apply, swap_apply_left]
  have hfb : (rot * swap a b) b = rot a := by simp only [Perm.mul_apply, swap_apply_right]
  have hfx : (rot * swap a b) x = rot x := by simp only [Perm.mul_apply, hsx]
  have hfirst : eraseAt (rot * swap a b) a b = rot a := by
    rw [eraseAt_apply_other _ _ _ hab.symm, hfb, if_neg hra]
  unfold contractedRotation
  rw [eraseAt_apply_other _ _ _ hxb, hfirst,
    eraseAt_apply_other _ _ _ hxa, hfx, hfa]
  by_cases hx : rot x = a
  · simp [hx, hrb]
  · simp [hx]
theorem ad:0=0:=rfl
end
mutual
theorem contracted_apply_all (rot : Perm α) (a b x : α) (hab : a ≠ b)
    (hxa : x ≠ a) (hxb : x ≠ b) :
    contractedRotation rot a b x =
      if rot x = a then (if rot b = b then rot a else rot b)
      else if rot x = b then (if rot a = a then rot b else rot a) else rot x := by
  have hsx : swap a b x = x := swap_apply_of_ne_of_ne hxa hxb
  have hfa : (rot * swap a b) a = rot b := by simp only [Perm.mul_apply, swap_apply_left]
  have hfb : (rot * swap a b) b = rot a := by simp only [Perm.mul_apply, swap_apply_right]
  have hfx : (rot * swap a b) x = rot x := by simp only [Perm.mul_apply, hsx]
  unfold contractedRotation
  rw [eraseAt_apply_other _ _ _ hxb,
    eraseAt_apply_other _ _ _ hab.symm, hfb, hfa,
    eraseAt_apply_other _ _ _ hxa, hfx, hfa]
  by_cases hx : rot x = a
  · have hra : rot a ≠ a := by intro h; exact hxa (rot.injective (hx.trans h.symm))
    simp [hx, hra]
  · simp [hx]
theorem ae:0=0:=rfl
end
end U4MapContractionRemain
namespace U4MapFaceDeletion
open Equiv U4MapOrbitErase U4MapInactiveCycles
variable {α : Type} [DecidableEq α] [Finite α]
noncomputable section
abbrev cycles (f : Perm α) : ℤ := Nat.card (Quot f.SameCycle)
mutual
theorem eraseAt_of_fixed (f : Perm α) (a : α) (ha : f a = a) : eraseAt f a = f := by
  simp [eraseAt, ha]
  rfl
theorem aa:0=0:=rfl
end
mutual
theorem cycles_erase (f : Perm α) (a : α) :
    cycles (eraseAt f a) = cycles f + if f a = a then 0 else 1 := by
  by_cases h : f a = a
  · rw [eraseAt_of_fixed f a h, if_pos h, add_zero]
  · rw [if_neg h]
    exact_mod_cast erase_numCycles f a h
theorem ab:0=0:=rfl
end
mutual
theorem erase_fixed_iff (f : Perm α) (a b : α) (hab : a ≠ b) :
    eraseAt f a b = b ↔ f b = b ∨ f a = b ∧ f b = a := by
  rw [eraseAt_apply_other f a b hab.symm]
  by_cases hba : f b = a
  · simp only [if_pos hba]
    constructor
    · intro h
      exact Or.inr ⟨h, hba⟩
    · rintro (h | h)
      · exact False.elim (hab (hba.symm.trans h))
      · exact h.1
  · rw [if_neg hba]
    simp only [hba, and_false, or_false]
theorem ac:0=0:=rfl
end
def erasedTwo (f : Perm α) (a b : α) : Perm α := eraseAt (eraseAt f a) b
mutual
theorem erasedTwo_fixed (f : Perm α) (a b : α) (hab : a ≠ b) :
    ∀ x ∈ ({a, b} : Finset α), erasedTwo f a b x = x := by
  intro x hx
  rcases Finset.mem_insert.mp hx with hxa | hxb
  · rw [hxa, erasedTwo, eraseAt_commute f a b hab, eraseAt_fixed]
  · have hxb' := Finset.mem_singleton.mp hxb
    rw [hxb', erasedTwo, eraseAt_fixed]
theorem ad:0=0:=rfl
end
def deleteTwo (f : Perm α) (a b : α) (hab : a ≠ b) :
    Perm {x : α // x ∉ ({a, b} : Finset α)} :=
  outsidePerm (erasedTwo f a b) {a, b} (erasedTwo_fixed f a b hab)
mutual
theorem cycles_erasedTwo (f : Perm α) (a b : α) (hab : a ≠ b) :
    cycles (erasedTwo f a b) = cycles f + 2 -
      (if f a = a then 1 else 0) - (if f b = b then 1 else 0) -
        (if f a = b ∧ f b = a then 1 else 0) := by
  rw [erasedTwo, cycles_erase, cycles_erase]
  have he := erase_fixed_iff f a b hab
  by_cases ha : f a = a
  · have hswap : ¬ (f a = b ∧ f b = a) := by rintro ⟨h, _⟩; exact hab (ha.symm.trans h)
    by_cases hb : f b = b
    · have hfix := he.mpr (Or.inl hb)
      simp [ha, hb, hswap, hfix, hab, hab.symm] <;> omega
    · have hfix : eraseAt f a b ≠ b := by
        intro h; rcases he.mp h with h | h
        · exact hb h
        · exact hswap h
      simp [ha, hb, hswap, hfix, hab, hab.symm] <;> omega
  · by_cases hb : f b = b
    · have hswap : ¬ (f a = b ∧ f b = a) := by
        rintro ⟨_, h⟩; exact hab (h.symm.trans hb)
      have hfix := he.mpr (Or.inl hb)
      simp [ha, hb, hswap, hfix, hab, hab.symm] <;> omega
    · by_cases hs : f a = b ∧ f b = a
      · have hfix := he.mpr (Or.inr hs)
        simp [ha, hb, hs, hfix, hab, hab.symm] <;> omega
      · have hfix : eraseAt f a b ≠ b := by
          intro h; rcases he.mp h with h | h
          · exact hb h
          · exact hs h
        simp [ha, hb, hs, hfix, hab, hab.symm] <;> omega
theorem ae:0=0:=rfl
end
mutual
theorem cycles_deleteTwo (f : Perm α) (a b : α) (hab : a ≠ b) :
    (Nat.card (Quot (deleteTwo f a b hab).SameCycle) : ℤ) = cycles f -
      (if f a = a then 1 else 0) - (if f b = b then 1 else 0) -
        (if f a = b ∧ f b = a then 1 else 0) := by
  have h := numCycles_split (erasedTwo f a b) {a, b} (erasedTwo_fixed f a b hab)
  have hc : ({a, b} : Finset α).card = 2 := by simp [hab]
  rw [hc] at h
  have hz := cycles_erasedTwo f a b hab
  have hInt := congrArg (fun n : ℕ => (n : ℤ)) h
  change cycles (erasedTwo f a b) =
    ((2 + Nat.card (Quot (deleteTwo f a b hab).SameCycle) : ℕ) : ℤ) at hInt
  push_cast at hInt
  omega
theorem af:0=0:=rfl
end
mutual
theorem face_delete_correction (rot pair : Perm α) (a b : α) (hab : a ≠ b)
    (hp : pair a = b) (hq : pair b = a) :
    (Nat.card (Quot (deleteTwo (rot * pair) a b hab).SameCycle) : ℤ) =
      cycles (rot * pair) - (if rot b = a then 1 else 0) -
        (if rot a = b then 1 else 0) - (if rot a = a ∧ rot b = b then 1 else 0) := by
  rw [cycles_deleteTwo]
  simp only [Perm.mul_apply, hp, hq]
  simp only [and_comm]
theorem ag:0=0:=rfl
end
end
end U4MapFaceDeletion
namespace U4MapRootCut
open Polynomial Equiv U4MapMatching U4MapOrbitErase U4MapContraction U4MapContractionRemain
  U4MapFaceDeletion
variable {α : Type} [DecidableEq α] [Fintype α]
noncomputable section
def partnerEquiv (a : α) : Matching α ≃
    Σ b : {b : α // b ≠ a}, Matching (Remaining a b.val) :=
  (Equiv.sigmaFiberEquiv (fun M : Matching α => (⟨M a, M.noFixed a⟩ : {b : α // b ≠ a}))).symm.trans
    (Equiv.sigmaCongrRight (fun b =>
      (Equiv.subtypeEquivRight (fun M : Matching α => (Subtype.ext_iff :
        (⟨M a, M.noFixed a⟩ : {b : α // b ≠ a}) = b ↔ M a = b.val))).trans
        (removePairEquiv a b.val b.2.symm)))
def outsideEquiv (a b : α) : Remaining a b ≃ {x : α // x ∉ ({a,b} : Finset α)} :=
  Equiv.subtypeEquivRight (fun x => by simp only [Finset.mem_insert,
    Finset.mem_singleton, not_or, ne_eq])
mutual
theorem remaining_face_apply (rot : Perm α) (M : Matching α) (a b : α)
    (h : M a = b) (x : Remaining a b) :
    ((remainingRotation rot a b * toPerm (restrict M h)) x).val =
      erasedTwo (rot * toPerm M) a b x.val := by
  have hpair : eraseAt (toPerm M) a x.val = M x.val := by
    rw [eraseAt_apply_other _ _ _ x.2.1]
    exact if_neg (remaining_closed M h x).1
  have he := congrArg (fun f : Perm α => f x.val)
    (contraction_face rot (toPerm M) a b h (partner_reverse M h))
  simp only [Perm.mul_apply, hpair] at he
  exact he
theorem aa:0=0:=rfl
end
mutual
theorem remaining_face_cycles (rot : Perm α) (M : Matching α) (a b : α)
    (hab : a ≠ b) (h : M a = b) :
    Nat.card (Quot (remainingRotation rot a b * toPerm (restrict M h)).SameCycle) =
      Nat.card (Quot (deleteTwo (rot * toPerm M) a b hab).SameCycle) := by
  apply U4MapRelabel.numCycles_eq (outsideEquiv a b)
  intro x
  apply Subtype.ext
  exact remaining_face_apply rot M a b h x
theorem ab:0=0:=rfl
end
def correction (rot : Perm α) (a b : α) : ℕ :=
  (if rot b = a then 1 else 0) + (if rot a = b then 1 else 0) +
    (if rot a = a ∧ rot b = b then 1 else 0)
mutual
theorem root_cut_faces (rot : Perm α) (M : Matching α) (a b : α)
    (hab : a ≠ b) (h : M a = b) :
    Nat.card (Quot (rot * toPerm M).SameCycle) =
      correction rot a b +
        Nat.card (Quot (remainingRotation rot a b * toPerm (restrict M h)).SameCycle) := by
  rw [remaining_face_cycles rot M a b hab h]
  have hc := face_delete_correction rot (toPerm M) a b hab h (partner_reverse M h)
  dsimp only [cycles] at hc
  unfold correction
  split_ifs at * <;> omega
theorem ac:0=0:=rfl
end
def faceWeight (rot : Perm α) (M : Matching α) : ℚ[X] :=
  Polynomial.X ^ Nat.card (Quot (rot * toPerm M).SameCycle)
def moment (rot : Perm α) : ℚ[X] := by
  classical
  letI : Fintype (Matching α) := Fintype.ofFinite _
  exact ∑ M : Matching α, faceWeight rot M
end
end U4MapRootCut
namespace U4MapRootCut
open Polynomial Equiv U4MapMatching U4MapContractionRemain
variable {α β : Type} [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]
noncomputable section
def relabelMatching (e : α ≃ β) (M : Matching α) : Matching β where
  toFun y := e (M (e.symm y))
  involutive y := by
    change e (M (e.symm (e (M (e.symm y))))) = y
    rw [e.symm_apply_apply, M.involutive, e.apply_symm_apply]
  noFixed y h := by
    apply M.noFixed (e.symm y)
    apply e.injective
    simpa only [Equiv.apply_symm_apply] using h
def matchingRelabelEquiv (e : α ≃ β) : Matching α ≃ Matching β where
  toFun := relabelMatching e
  invFun := relabelMatching e.symm
  left_inv M := by apply U4MapMatching.ext; intro x; simp [relabelMatching]
  right_inv M := by apply U4MapMatching.ext; intro x; simp [relabelMatching]
mutual
theorem moment_congr (e : α ≃ β) (rot : Perm α) (rot' : Perm β)
    (hr : ∀ x, e (rot x) = rot' (e x)) : moment rot = moment rot' := by
  classical
  letI : Fintype (Matching α) := Fintype.ofFinite _
  letI : Fintype (Matching β) := Fintype.ofFinite _
  unfold moment
  apply Fintype.sum_equiv (matchingRelabelEquiv e)
  intro M
  unfold faceWeight
  congr 1
  apply U4MapRelabel.numCycles_eq e
  intro x
  change e (rot (M x)) = rot' (e (M (e.symm (e x))))
  rw [e.symm_apply_apply]
  exact hr (M x)
theorem ad:0=0:=rfl
end
end
end U4MapRootCut
namespace U4MapLoopCoordinates
open Equiv U4MapMatching
variable {β : Type}
noncomputable section
def rootDart (n : ℕ) (hn : 2 ≤ n) : Fin n ⊕ β := Sum.inl ⟨0, by omega⟩
def partnerDart (n : ℕ) (hn : 2 ≤ n) (k : Fin (n - 1)) : Fin n ⊕ β :=
  Sum.inl ⟨k.val + 1, by have hk := k.isLt; omega⟩
def loopTo (n : ℕ) (hn : 2 ≤ n) (k : Fin (n - 1))
    (x : Remaining (rootDart n hn : Fin n ⊕ β) (partnerDart n hn k)) :
    Fin k.val ⊕ (Fin (n - k.val - 2) ⊕ β) := by
  rcases x with ⟨x, hx⟩
  cases x with
  | inl s =>
    have hs0 : s.val ≠ 0 := by
      intro h
      apply hx.1
      exact congrArg Sum.inl (Fin.ext h)
    have hsk : s.val ≠ k.val + 1 := by
      intro h
      apply hx.2
      exact congrArg Sum.inl (Fin.ext h)
    by_cases h : s.val < k.val + 1
    · exact Sum.inl ⟨s.val - 1, by omega⟩
    · exact Sum.inr (Sum.inl ⟨s.val - (k.val + 2), by have hs := s.isLt; omega⟩)
  | inr y => exact Sum.inr (Sum.inr y)
def loopInv (n : ℕ) (hn : 2 ≤ n) (k : Fin (n - 1))
    (x : Fin k.val ⊕ (Fin (n - k.val - 2) ⊕ β)) :
    Remaining (rootDart n hn : Fin n ⊕ β) (partnerDart n hn k) := by
  have hk := k.isLt
  cases x with
  | inl t =>
    refine ⟨Sum.inl ⟨t.val + 1, by have ht := t.isLt; omega⟩, ?_, ?_⟩
    · intro h
      have hv := congrArg (fun z : Fin n ⊕ β => z.elim Fin.val (fun _ => 0)) h
      change t.val + 1 = 0 at hv
      omega
    · intro h
      have hv := congrArg (fun z : Fin n ⊕ β => z.elim Fin.val (fun _ => 0)) h
      change t.val + 1 = k.val + 1 at hv
      have ht := t.isLt
      omega
  | inr x =>
    cases x with
    | inl t =>
      refine ⟨Sum.inl ⟨t.val + k.val + 2, by have ht := t.isLt; omega⟩, ?_, ?_⟩
      · intro h
        have hv := congrArg (fun z : Fin n ⊕ β => z.elim Fin.val (fun _ => 0)) h
        change t.val + k.val + 2 = 0 at hv
        omega
      · intro h
        have hv := congrArg (fun z : Fin n ⊕ β => z.elim Fin.val (fun _ => 0)) h
        change t.val + k.val + 2 = k.val + 1 at hv
        omega
    | inr y =>
      exact ⟨Sum.inr y, by simp [rootDart], by simp [partnerDart]⟩
def loopEquiv (n : ℕ) (hn : 2 ≤ n) (k : Fin (n - 1)) :
    Remaining (rootDart n hn : Fin n ⊕ β) (partnerDart n hn k) ≃
      Fin k.val ⊕ (Fin (n - k.val - 2) ⊕ β) where
  toFun := loopTo n hn k
  invFun := loopInv n hn k
  left_inv x := by
    rcases x with ⟨x, hx⟩
    apply Subtype.ext
    cases x with
    | inl s =>
      have hs0 : s.val ≠ 0 := by
        intro h
        apply hx.1
        exact congrArg Sum.inl (Fin.ext h)
      have hsk : s.val ≠ k.val + 1 := by
        intro h
        apply hx.2
        exact congrArg Sum.inl (Fin.ext h)
      by_cases h : s.val < k.val + 1
      · have ht : loopTo n hn k ⟨Sum.inl s, hx⟩ =
            Sum.inl ⟨s.val - 1, by omega⟩ := by
          simp [loopTo, h]
        rw [ht]
        change Sum.inl (⟨s.val - 1 + 1, _⟩ : Fin n) = Sum.inl s
        apply congrArg Sum.inl
        apply Fin.ext
        simp only
        omega
      · have ht : loopTo n hn k ⟨Sum.inl s, hx⟩ =
            Sum.inr (Sum.inl ⟨s.val - (k.val + 2), by have hs := s.isLt; omega⟩) := by
          simp [loopTo, h]
        rw [ht]
        change Sum.inl (⟨s.val - (k.val + 2) + k.val + 2, _⟩ : Fin n) = Sum.inl s
        apply congrArg Sum.inl
        apply Fin.ext
        simp only
        omega
    | inr y => rfl
  right_inv x := by
    cases x with
    | inl t =>
      have ht := t.isLt
      have h : t.val + 1 < k.val + 1 := by omega
      simp only [loopInv, loopTo, dif_pos h]
      congr 1
    | inr x =>
      cases x with
      | inl t =>
        have h : ¬ t.val + k.val + 2 < k.val + 1 := by omega
        simp only [loopInv, loopTo, dif_neg h]
        congr 1
        congr 1
        apply Fin.ext
        simp only
        omega
      | inr y => rfl
end
end U4MapLoopCoordinates
namespace U4MapLoopCoordinates
open Equiv U4MapMatching U4MapContraction U4MapContractionRemain
variable {β : Type} [DecidableEq β]
noncomputable section
mutual
theorem rotate_val {n : ℕ} (s : Fin n) :
    (finRotate n s).val = if s.val + 1 < n then s.val + 1 else 0 := by
  cases n with
  | zero => exact Fin.elim0 s
  | succ n =>
    rw [coe_finRotate]
    by_cases h : s = Fin.last n
    · subst s
      simp
    · have hi := Fin.val_lt_last h
      simp only [if_neg h, if_pos (show s.val + 1 < n + 1 by omega)]
theorem aa:0=0:=rfl
end
mutual
theorem rotate_ne_self {n : ℕ} (hn : 2 ≤ n) (s : Fin n) : finRotate n s ≠ s := by
  intro h
  have hv := congrArg Fin.val h
  rw [rotate_val] at hv
  have hs := s.isLt
  split_ifs at hv <;> omega
theorem ab:0=0:=rfl
end
def parentRotation (n : ℕ) (R : Perm β) : Perm (Fin n ⊕ β) :=
  Equiv.sumCongr (finRotate n) R
def childRotation (n : ℕ) (k : Fin (n - 1)) (R : Perm β) :
    Perm (Fin k.val ⊕ (Fin (n - k.val - 2) ⊕ β)) :=
  Equiv.sumCongr (finRotate k.val) (Equiv.sumCongr (finRotate (n - k.val - 2)) R)
mutual
theorem root_ne_partner (n : ℕ) (hn : 2 ≤ n) (k : Fin (n - 1)) :
    (rootDart n hn : Fin n ⊕ β) ≠ partnerDart n hn k := by
  intro h
  have hv := congrArg (fun x : Fin n ⊕ β => x.elim Fin.val (fun _ => 0)) h
  change 0 = k.val + 1 at hv
  omega
theorem ac:0=0:=rfl
end
mutual
theorem parent_root_not_fixed (n : ℕ) (hn : 2 ≤ n) (R : Perm β) :
    parentRotation n R (rootDart n hn) ≠ rootDart n hn := by
  intro h
  exact rotate_ne_self hn _ (Sum.inl.inj h)
theorem ad:0=0:=rfl
end
mutual
theorem parent_partner_not_fixed (n : ℕ) (hn : 2 ≤ n)
    (k : Fin (n - 1)) (R : Perm β) :
    parentRotation n R (partnerDart n hn k) ≠ partnerDart n hn k := by
  intro h
  exact rotate_ne_self hn _ (Sum.inl.inj h)
theorem ae:0=0:=rfl
end
mutual
theorem loop_rotation_inverse (n : ℕ) (hn : 2 ≤ n) (k : Fin (n - 1)) (R : Perm β)
    (y : Fin k.val ⊕ (Fin (n - k.val - 2) ⊕ β)) :
    contractedRotation (parentRotation n R) (rootDart n hn) (partnerDart n hn k)
        (loopInv n hn k y).val = (loopInv n hn k (childRotation n k R y)).val := by
  classical
  rw [contracted_apply _ _ _ _ (root_ne_partner n hn k) (loopInv n hn k y).2.1
    (loopInv n hn k y).2.2 (parent_root_not_fixed n hn R)
    (parent_partner_not_fixed n hn k R)]
  have hk := k.isLt
  cases y with
  | inl t =>
    have ht := t.isLt
    simp only [loopInv, parentRotation, childRotation, Equiv.sumCongr_apply,
      Sum.map_inl, rootDart, partnerDart, Sum.inl.injEq, Fin.ext_iff]
    split_ifs <;> apply congrArg Sum.inl <;> apply Fin.ext <;>
      simp only [Fin.val_mk, rotate_val] at * <;> split_ifs at * <;> omega
  | inr y =>
    cases y with
    | inl t =>
      have ht := t.isLt
      simp only [loopInv, parentRotation, childRotation, Equiv.sumCongr_apply,
        Sum.map_inl, Sum.map_inr, rootDart, partnerDart, Sum.inl.injEq, Fin.ext_iff]
      split_ifs <;> apply congrArg Sum.inl <;> apply Fin.ext <;>
        simp only [Fin.val_mk, rotate_val] at * <;> split_ifs at * <;> omega
    | inr t =>
      simp [loopInv, parentRotation, childRotation, rootDart, partnerDart]
theorem af:0=0:=rfl
end
end
end U4MapLoopCoordinates
namespace U4MapLoopCoordinates
open Polynomial Equiv U4MapMatching U4MapContraction U4MapContractionRemain U4MapRootCut
variable {β : Type} [DecidableEq β] [Fintype β]
noncomputable section
mutual
theorem loop_rotation (n : ℕ) (hn : 2 ≤ n) (k : Fin (n - 1)) (R : Perm β)
    (x : Remaining (rootDart n hn : Fin n ⊕ β) (partnerDart n hn k)) :
    loopEquiv n hn k (remainingRotation (parentRotation n R) (rootDart n hn)
      (partnerDart n hn k) x) = childRotation n k R (loopEquiv n hn k x) := by
  let e := loopEquiv (β := β) n hn k
  apply e.symm.injective
  rw [e.symm_apply_apply]
  apply Subtype.ext
  change contractedRotation (parentRotation n R) (rootDart n hn) (partnerDart n hn k) x.val = _
  have h := loop_rotation_inverse n hn k R (e x)
  have hx : loopInv n hn k (e x) = x := e.left_inv x
  rw [hx] at h
  exact h
theorem ag:0=0:=rfl
end
abbrev loop_moment (n : ℕ) (hn : 2 ≤ n) (k : Fin (n - 1)) (R : Perm β) :
    moment (remainingRotation (parentRotation n R) (rootDart n hn) (partnerDart n hn k)) =
      moment (childRotation n k R) :=
  moment_congr (loopEquiv n hn k) _ _ (loop_rotation n hn k R)
mutual
theorem correction_loop (n : ℕ) (hn : 2 ≤ n) (k : Fin (n - 1)) (R : Perm β) :
    correction (parentRotation n R) (rootDart n hn) (partnerDart n hn k) =
      (if k.val = 0 then 1 else 0) + (if n - k.val - 2 = 0 then 1 else 0) := by
  have hk := k.isLt
  have h0 : parentRotation n R (rootDart n hn) = partnerDart n hn k ↔ k.val = 0 := by
    simp only [parentRotation, rootDart, partnerDart, Equiv.sumCongr_apply,
      Sum.map_inl, Sum.inl.injEq, Fin.ext_iff, rotate_val, Fin.val_mk]
    rw [if_pos (show 0 + 1 < n by omega)]
    omega
  have h1 : parentRotation n R (partnerDart n hn k) = rootDart n hn ↔
      n - k.val - 2 = 0 := by
    simp only [parentRotation, rootDart, partnerDart, Equiv.sumCongr_apply,
      Sum.map_inl, Sum.inl.injEq, Fin.ext_iff, rotate_val, Fin.val_mk]
    change (if k.val + 1 + 1 < n then k.val + 1 + 1 else 0) = 0 ↔ n - k.val - 2 = 0
    by_cases hz : n - k.val - 2 = 0
    · have hb : k.val + 1 + 1 = n := by omega
      simp [hb, hz]
    · have hb : k.val + 1 + 1 < n := by omega
      simp [hb, hz]
  have hf : ¬ (parentRotation n R (rootDart n hn) = rootDart n hn ∧
      parentRotation n R (partnerDart n hn k) = partnerDart n hn k) := by
    intro h
    exact parent_root_not_fixed n hn R h.1
  simp only [correction, h0, h1, if_neg hf, add_zero, zero_add, add_comm]
theorem ah:0=0:=rfl
end
end
end U4MapLoopCoordinates
namespace U4MapMergeCoordinates
open Equiv U4MapMatching
variable {β : Type}
noncomputable section
def rootDart (n m : ℕ) (hn : 0 < n) : Fin n ⊕ (Fin m ⊕ β) :=
  Sum.inl ⟨0, hn⟩
def partnerDart (n m : ℕ) (hm : 0 < m) : Fin n ⊕ (Fin m ⊕ β) :=
  Sum.inr (Sum.inl ⟨0, hm⟩)
def mergeTo (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (x : Remaining (rootDart n m hn : Fin n ⊕ (Fin m ⊕ β)) (partnerDart n m hm)) :
    Fin (n + m - 2) ⊕ β := by
  rcases x with ⟨x,hx⟩
  cases x with
  | inl s =>
    have hs0 : s.val ≠ 0 := by
      intro h
      apply hx.1
      exact congrArg Sum.inl (Fin.ext h)
    exact Sum.inl ⟨m - 1 + (s.val - 1), by have hs := s.isLt; omega⟩
  | inr x =>
    cases x with
    | inl t =>
      have ht0 : t.val ≠ 0 := by
        intro h
        apply hx.2
        exact congrArg (fun z => Sum.inr (Sum.inl z)) (Fin.ext h)
      exact Sum.inl ⟨t.val - 1, by have ht := t.isLt; omega⟩
    | inr b => exact Sum.inr b
def mergeInv (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (y : Fin (n + m - 2) ⊕ β) :
    Remaining (rootDart n m hn : Fin n ⊕ (Fin m ⊕ β)) (partnerDart n m hm) := by
  cases y with
  | inl t =>
    by_cases h : t.val < m - 1
    · refine ⟨Sum.inr (Sum.inl ⟨t.val + 1, by omega⟩), ?_, ?_⟩
      · simp [rootDart]
      · intro he
        have hv := congrArg (fun x : Fin n ⊕ (Fin m ⊕ β) =>
          x.elim (fun _ => 0) (fun z => z.elim Fin.val (fun _ => 0))) he
        change t.val + 1 = 0 at hv
        omega
    · refine ⟨Sum.inl ⟨t.val - (m - 1) + 1, by have ht := t.isLt; omega⟩, ?_, ?_⟩
      · intro he
        have hv := congrArg (fun x : Fin n ⊕ (Fin m ⊕ β) => x.elim Fin.val (fun _ => 0)) he
        change t.val - (m - 1) + 1 = 0 at hv
        omega
      · simp [partnerDart]
  | inr b => exact ⟨Sum.inr (Sum.inr b), by simp [rootDart], by simp [partnerDart]⟩
def mergeEquiv (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    Remaining (rootDart n m hn : Fin n ⊕ (Fin m ⊕ β)) (partnerDart n m hm) ≃
      Fin (n + m - 2) ⊕ β where
  toFun := mergeTo n m hn hm
  invFun := mergeInv n m hn hm
  left_inv x := by
    rcases x with ⟨x,hx⟩
    apply Subtype.ext
    cases x with
    | inl s =>
      have hs0 : s.val ≠ 0 := by
        intro h; apply hx.1; exact congrArg Sum.inl (Fin.ext h)
      have hs := s.isLt
      have ht : mergeTo n m hn hm ⟨Sum.inl s,hx⟩ =
          Sum.inl ⟨m - 1 + (s.val - 1), by omega⟩ := rfl
      rw [ht]
      have h : ¬ m - 1 + (s.val - 1) < m - 1 := by omega
      simp only [mergeInv, dif_neg h]
      apply congrArg Sum.inl
      apply Fin.ext
      simp only
      omega
    | inr x =>
      cases x with
      | inl t =>
        have ht0 : t.val ≠ 0 := by
          intro h; apply hx.2; exact congrArg (fun z => Sum.inr (Sum.inl z)) (Fin.ext h)
        have ht := t.isLt
        have hh : mergeTo n m hn hm ⟨Sum.inr (Sum.inl t),hx⟩ =
            Sum.inl ⟨t.val - 1, by omega⟩ := rfl
        rw [hh]
        have h : t.val - 1 < m - 1 := by omega
        simp only [mergeInv, dif_pos h]
        apply congrArg (fun z => Sum.inr (Sum.inl z))
        apply Fin.ext
        simp only
        omega
      | inr b => rfl
  right_inv y := by
    cases y with
    | inl t =>
      have ht := t.isLt
      by_cases h : t.val < m - 1
      · let z : Remaining (rootDart n m hn : Fin n ⊕ (Fin m ⊕ β)) (partnerDart n m hm) :=
          ⟨Sum.inr (Sum.inl ⟨t.val + 1, by omega⟩), by simp [rootDart], by
            intro he
            have hv := congrArg (fun x : Fin n ⊕ (Fin m ⊕ β) =>
              x.elim (fun _ => 0) (fun z => z.elim Fin.val (fun _ => 0))) he
            change t.val + 1 = 0 at hv
            omega⟩
        have hi : mergeInv n m hn hm (Sum.inl t) = z := by
          apply Subtype.ext
          simp [mergeInv, h, z]
        rw [hi]
        change Sum.inl (⟨t.val + 1 - 1, _⟩ : Fin (n + m - 2)) = Sum.inl t
        apply congrArg Sum.inl
        apply Fin.ext
        simp only
        omega
      · let z : Remaining (rootDart n m hn : Fin n ⊕ (Fin m ⊕ β)) (partnerDart n m hm) :=
          ⟨Sum.inl ⟨t.val - (m - 1) + 1, by omega⟩, by
            intro he
            have hv := congrArg (fun x : Fin n ⊕ (Fin m ⊕ β) => x.elim Fin.val (fun _ => 0)) he
            change t.val - (m - 1) + 1 = 0 at hv
            omega, by simp [partnerDart]⟩
        have hi : mergeInv n m hn hm (Sum.inl t) = z := by
          apply Subtype.ext
          simp [mergeInv, h, z]
        rw [hi]
        change Sum.inl (⟨m - 1 + (t.val - (m - 1) + 1 - 1), _⟩ : Fin (n + m - 2)) = Sum.inl t
        apply congrArg Sum.inl
        apply Fin.ext
        simp only
        omega
    | inr b => rfl
end
end U4MapMergeCoordinates
namespace U4MapMergeCoordinates
open Equiv U4MapMatching U4MapContraction U4MapContractionRemain
variable {β : Type} [DecidableEq β]
noncomputable section
def parentRotation (n m : ℕ) (R : Perm β) : Perm (Fin n ⊕ (Fin m ⊕ β)) :=
  Equiv.sumCongr (finRotate n) (Equiv.sumCongr (finRotate m) R)
def childRotation (n m : ℕ) (R : Perm β) : Perm (Fin (n + m - 2) ⊕ β) :=
  Equiv.sumCongr (finRotate (n + m - 2)) R
mutual
theorem root_ne_partner (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    (rootDart n m hn : Fin n ⊕ (Fin m ⊕ β)) ≠ partnerDart n m hm := by
  simp [rootDart, partnerDart]
theorem aa:0=0:=rfl
end
mutual
theorem mergeInv_val (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (t : Fin (n + m - 2)) :
    (mergeInv n m hn hm (Sum.inl t : Fin (n + m - 2) ⊕ β)).val =
      if h : t.val < m - 1 then Sum.inr (Sum.inl ⟨t.val + 1, by omega⟩)
      else Sum.inl ⟨t.val - (m - 1) + 1, by have ht := t.isLt; omega⟩ := by
  by_cases h : t.val < m - 1 <;> simp [mergeInv, h]
theorem ab:0=0:=rfl
end
mutual
theorem merge_rotation_inverse (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (R : Perm β)
    (y : Fin (n + m - 2) ⊕ β) :
    contractedRotation (parentRotation n m R) (rootDart n m hn) (partnerDart n m hm)
        (mergeInv n m hn hm y).val =
      (mergeInv n m hn hm (childRotation n m R y)).val := by
  classical
  rw [contracted_apply_all _ _ _ _ (root_ne_partner n m hn hm)
    (mergeInv n m hn hm y).2.1 (mergeInv n m hn hm y).2.2]
  cases y with
  | inl t =>
    have ht := t.isLt
    have hrot := U4MapLoopCoordinates.rotate_val t
    simp only [childRotation, Equiv.sumCongr_apply, Sum.map_inl, mergeInv_val]
    split_ifs <;>
      simp only [parentRotation, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        rootDart, partnerDart, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr,
        Sum.inr_ne_inl, Fin.ext_iff, U4MapLoopCoordinates.rotate_val] at * <;>
      split_ifs at * <;>
      (try simp_all only [Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl,
        Fin.ext_iff, Fin.val_mk]) <;>
      (have hrot2 := U4MapLoopCoordinates.rotate_val t
       split_ifs at hrot2 <;> omega)
  | inr t => simp [mergeInv, childRotation, parentRotation, rootDart, partnerDart]
theorem ac:0=0:=rfl
end
end
end U4MapMergeCoordinates
namespace U4MapOddCentral
open Polynomial
noncomputable section
def evenFactor (a : ℕ) : ℚ[X] :=
  ∏ i ∈ Finset.range a, (X - C ((2 * (i + 1) : ℚ) ^ 2))
def oddFactor (a : ℕ) : ℚ[X] :=
  ∏ i ∈ Finset.range a, (X - C ((2 * i + 1 : ℚ) ^ 2))
def B (a : ℕ) (x : ℚ) : ℚ := x * (evenFactor a).eval (x ^ 2)
def D (a : ℕ) (x : ℚ) : ℚ := x * (oddFactor a).eval (x ^ 2)
abbrev B_zero (a : ℕ) : B a 0 = 0 := by simp [B]
abbrev B_neg (a : ℕ) (x : ℚ) : B a (-x) = -B a x := by simp [B]
mutual
theorem B_succ (a : ℕ) (x : ℚ) :
    B (a + 1) x = (x ^ 2 - (2 * (a + 1) : ℚ) ^ 2) * B a x := by
  simp only [B, evenFactor, Finset.prod_range_succ, eval_mul, eval_sub, eval_X, eval_C]
  ring
theorem aa:0=0:=rfl
end
mutual
theorem D_succ (a : ℕ) (x : ℚ) :
    D (a + 1) x = (x ^ 2 - (2 * a + 1 : ℚ) ^ 2) * D a x := by
  simp only [D, oddFactor, Finset.prod_range_succ, eval_mul, eval_sub, eval_X, eval_C]
  ring
theorem ab:0=0:=rfl
end
mutual
theorem B_shift (a : ℕ) (x : ℚ) :
    B (a + 1) (x + 2) = (x + (2 * a + 2 : ℚ)) * (x + (2 * a + 4 : ℚ)) * B a x := by
  induction a with
  | zero => simp [B, evenFactor]; ring
  | succ a ih =>
    rw [B_succ (a + 1), ih, B_succ a]
    push_cast
    ring
theorem ac:0=0:=rfl
end
mutual
theorem B_shift_left (a : ℕ) (x : ℚ) :
    B (a + 1) (x - 2) = (x - (2 * a + 2 : ℚ)) * (x - (2 * a + 4 : ℚ)) * B a x := by
  have h := B_shift a (-x)
  have hn := B_neg (a + 1) (x - 2)
  rw [show -(x - 2) = -x + 2 by ring] at hn
  rw [B_neg] at h
  rw [hn] at h
  linear_combination -h
theorem ad:0=0:=rfl
end
mutual
theorem B_second (a : ℕ) (x : ℚ) :
    B (a + 1) (x + 2) - 2 * B (a + 1) x + B (a + 1) (x - 2) =
      4 * (2 * a + 2 : ℚ) * (2 * a + 3 : ℚ) * B a x := by
  rw [B_shift, B_shift_left, B_succ]
  push_cast
  ring
theorem ae:0=0:=rfl
end
def antiEven (a : ℕ) : ℚ[X] :=
  C ((2 * (2 * a + 2 : ℚ) * (2 * a + 3))⁻¹) * X * (evenFactor (a + 1)).comp (X ^ 2)
def antiOdd (a : ℕ) : ℚ[X] := antiEven a - C ((antiEven a).eval 1) * X
mutual
theorem antiEven_eval (a : ℕ) (x : ℚ) :
    (antiEven a).eval x = B (a + 1) x / (2 * (2 * a + 2 : ℚ) * (2 * a + 3)) := by
  simp only [antiEven, eval_mul, eval_C, eval_X, eval_comp, eval_pow, B, div_eq_mul_inv]
  ring
theorem af:0=0:=rfl
end
mutual
theorem antiEven_neg (a : ℕ) (x : ℚ) :
    (antiEven a).eval (-x) = -(antiEven a).eval x := by
  rw [antiEven_eval, antiEven_eval, B_neg]
  ring
theorem ag:0=0:=rfl
end
mutual
theorem antiOdd_neg (a : ℕ) (x : ℚ) :
    (antiOdd a).eval (-x) = -(antiOdd a).eval x := by
  simp only [antiOdd, eval_sub, eval_mul, eval_C, eval_X, antiEven_neg]
  ring
theorem ah:0=0:=rfl
end
mutual
theorem antiEven_two (a : ℕ) : (antiEven a).eval 2 = 0 := by
  have h := B_shift a 0
  simp only [zero_add, B_zero, mul_zero] at h
  rw [antiEven_eval, h, zero_div]
theorem ai:0=0:=rfl
end
abbrev antiOdd_one (a : ℕ) : (antiOdd a).eval 1 = 0 := by simp [antiOdd]
mutual
theorem antiEven_second (a : ℕ) (x : ℚ) :
    (antiEven a).eval (x + 2) - 2 * (antiEven a).eval x + (antiEven a).eval (x - 2) =
      2 * B a x := by
  have hd : (2 * (2 * a + 2 : ℚ) * (2 * a + 3)) ≠ 0 := by positivity
  simp only [antiEven_eval]
  calc
    _ = (B (a + 1) (x + 2) - 2 * B (a + 1) x + B (a + 1) (x - 2)) /
        (2 * (2 * a + 2 : ℚ) * (2 * a + 3)) := by ring
    _ = _ := by rw [B_second]; field_simp; ring
theorem aj:0=0:=rfl
end
mutual
theorem antiOdd_second (a : ℕ) (x : ℚ) :
    (antiOdd a).eval (x + 2) - 2 * (antiOdd a).eval x + (antiOdd a).eval (x - 2) =
      2 * B a x := by
  have h := antiEven_second a x
  simp only [antiOdd, eval_sub, eval_mul, eval_C, eval_X]
  linear_combination h
theorem ak:0=0:=rfl
end
end
end U4MapOddCentral
namespace U4MapOddCentral
open Polynomial
noncomputable section
abbrev evenFactor_monic (a : ℕ) : (evenFactor a).Monic :=
  monic_prod_X_sub_C (fun i : ℕ => (2 * (i + 1) : ℚ) ^ 2) _
mutual
theorem evenFactor_natDegree (a : ℕ) : (evenFactor a).natDegree = a := by
  unfold evenFactor
  rw [natDegree_finsetProd_X_sub_C_eq_card]
  simp
theorem al:0=0:=rfl
end
def evenSeq : Polynomial.Sequence ℚ where
  elems' := evenFactor
  degree_eq' a := (degree_eq_natDegree (evenFactor_monic a).ne_zero).trans
    (congrArg Nat.cast (evenFactor_natDegree a))
mutual
theorem evenSeq_unit (a : ℕ) : IsUnit (evenSeq a).leadingCoeff := by
  exact isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (evenSeq.ne_zero a))
theorem am:0=0:=rfl
end
def evenBasis : Module.Basis ℕ ℚ ℚ[X] := evenSeq.basis evenSeq_unit
abbrev evenBasis_apply (a : ℕ) : evenBasis a = evenFactor a :=
  Polynomial.Sequence.basis_eq_self _ _ a
def antiChoice (e : Bool) (a : ℕ) : ℚ[X] := if e then antiOdd a else antiEven a
def antiMap (e : Bool) : ℚ[X] →ₗ[ℚ] ℚ[X] := evenBasis.constr ℚ (antiChoice e)
mutual
theorem antiMap_basis (e : Bool) (a : ℕ) : antiMap e (evenFactor a) = antiChoice e a := by
  rw [← evenBasis_apply]
  exact Module.Basis.constr_basis _ _ _ _
theorem an:0=0:=rfl
end
mutual
theorem antiChoice_second (e : Bool) (a : ℕ) (x : ℚ) :
    (antiChoice e a).eval (x + 2) - 2 * (antiChoice e a).eval x +
      (antiChoice e a).eval (x - 2) = 2 * B a x := by
  cases e
  · exact antiEven_second a x
  · exact antiOdd_second a x
theorem ao:0=0:=rfl
end
mutual
theorem antiChoice_neg (e : Bool) (a : ℕ) (x : ℚ) :
    (antiChoice e a).eval (-x) = -(antiChoice e a).eval x := by
  cases e
  · exact antiEven_neg a x
  · exact antiOdd_neg a x
theorem ap:0=0:=rfl
end
mutual
theorem antiChoice_boundary (e : Bool) (a : ℕ) :
    (antiChoice e a).eval (if e then 1 else 2) = 0 := by
  cases e
  · exact antiEven_two a
  · exact antiOdd_one a
theorem aq:0=0:=rfl
end
def secondMap (x : ℚ) : ℚ[X] →ₗ[ℚ] ℚ :=
  (aeval (x + 2)).toLinearMap - (2 : ℚ) • (aeval x).toLinearMap +
    (aeval (x - 2)).toLinearMap
mutual
theorem antiMap_second (e : Bool) (P : ℚ[X]) (x : ℚ) :
    (antiMap e P).eval (x + 2) - 2 * (antiMap e P).eval x +
      (antiMap e P).eval (x - 2) = 2 * x * P.eval (x ^ 2) := by
  have h : (secondMap x).comp (antiMap e) = (2 * x) • (aeval (x ^ 2)).toLinearMap := by
    apply evenBasis.ext
    intro a
    rw [evenBasis_apply]
    change (secondMap x) (antiMap e (evenFactor a)) = _
    rw [antiMap_basis]
    simpa only [secondMap, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      AlgHom.toLinearMap_apply, Polynomial.coe_aeval_eq_eval, smul_eq_mul, B, mul_assoc]
      using antiChoice_second e a x
  exact LinearMap.congr_fun h P
theorem ar:0=0:=rfl
end
mutual
theorem antiMap_neg (e : Bool) (P : ℚ[X]) (x : ℚ) :
    (antiMap e P).eval (-x) = -(antiMap e P).eval x := by
  have h : (aeval (-x)).toLinearMap.comp (antiMap e) =
      -(aeval x).toLinearMap.comp (antiMap e) := by
    apply evenBasis.ext
    intro a
    rw [evenBasis_apply]
    change (antiMap e (evenFactor a)).eval (-x) = -(antiMap e (evenFactor a)).eval x
    rw [antiMap_basis]
    exact antiChoice_neg e a x
  exact LinearMap.congr_fun h P
theorem as:0=0:=rfl
end
mutual
theorem antiMap_zero (e : Bool) (P : ℚ[X]) : (antiMap e P).eval 0 = 0 := by
  have h := antiMap_neg e P 0
  simp only [neg_zero] at h
  linarith
theorem au:0=0:=rfl
end
mutual
theorem antiMap_boundary (e : Bool) (P : ℚ[X]) :
    (antiMap e P).eval (if e then 1 else 2) = 0 := by
  have h : (aeval (if e then (1 : ℚ) else 2)).toLinearMap.comp (antiMap e) = 0 := by
    apply evenBasis.ext
    intro a
    rw [evenBasis_apply]
    change (antiMap e (evenFactor a)).eval (if e then 1 else 2) = 0
    rw [antiMap_basis]
    exact antiChoice_boundary e a
  exact LinearMap.congr_fun h P
theorem av:0=0:=rfl
end
mutual
theorem base_monic (a : ℕ) : (X * (evenFactor (a + 1)).comp (X ^ 2)).Monic := by
  exact monic_X.mul ((evenFactor_monic (a + 1)).comp (monic_X.pow 2) (by simp))
theorem ax:0=0:=rfl
end
mutual
theorem antiEven_natDegree (a : ℕ) : (antiEven a).natDegree = 2 * a + 3 := by
  have hd : (2 * (2 * a + 2 : ℚ) * (2 * a + 3)) ≠ 0 := by positivity
  unfold antiEven
  rw [mul_assoc, natDegree_C_mul (inv_ne_zero hd),
    natDegree_X_mul ((evenFactor_monic (a + 1)).comp (monic_X.pow 2) (by simp)).ne_zero,
    natDegree_comp, evenFactor_natDegree]
  simp
  omega
theorem ay:0=0:=rfl
end
mutual
theorem antiEven_leadingCoeff (a : ℕ) : (antiEven a).leadingCoeff =
    (2 * (2 * a + 2 : ℚ) * (2 * a + 3))⁻¹ := by
  unfold antiEven
  rw [mul_assoc, leadingCoeff_mul, leadingCoeff_C, (base_monic a).leadingCoeff, mul_one]
theorem ba:0=0:=rfl
end
mutual
theorem antiOdd_natDegree (a : ℕ) : (antiOdd a).natDegree = 2 * a + 3 := by
  have hlin : (C ((antiEven a).eval 1) * X).natDegree ≤ 1 := by
    calc
      _ ≤ (C ((antiEven a).eval 1)).natDegree + (X : ℚ[X]).natDegree := natDegree_mul_le
      _ = 1 := by simp
  unfold antiOdd
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [antiEven_natDegree]; omega), antiEven_natDegree]
theorem bb:0=0:=rfl
end
mutual
theorem antiOdd_leadingCoeff (a : ℕ) : (antiOdd a).leadingCoeff =
    (2 * (2 * a + 2 : ℚ) * (2 * a + 3))⁻¹ := by
  have hlin : (C ((antiEven a).eval 1) * X).natDegree ≤ 1 := by
    calc
      _ ≤ (C ((antiEven a).eval 1)).natDegree + (X : ℚ[X]).natDegree := natDegree_mul_le
      _ = 1 := by simp
  rw [antiOdd, leadingCoeff_sub_of_degree_lt (degree_lt_degree (by
    rw [antiEven_natDegree]; omega)), antiEven_leadingCoeff]
theorem bc:0=0:=rfl
end
mutual
theorem antiChoice_natDegree (e : Bool) (a : ℕ) : (antiChoice e a).natDegree = 2 * a + 3 := by
  cases e
  · exact antiEven_natDegree a
  · exact antiOdd_natDegree a
theorem bd:0=0:=rfl
end
mutual
theorem antiChoice_leadingCoeff (e : Bool) (a : ℕ) : (antiChoice e a).leadingCoeff =
    (2 * (2 * a + 2 : ℚ) * (2 * a + 3))⁻¹ := by
  cases e
  · exact antiEven_leadingCoeff a
  · exact antiOdd_leadingCoeff a
theorem be:0=0:=rfl
end
mutual
theorem antiChoice_ne_zero (e : Bool) (a : ℕ) : antiChoice e a ≠ 0 := by
  intro h
  have hdeg := antiChoice_natDegree e a
  rw [h, natDegree_zero] at hdeg
  omega
theorem bf:0=0:=rfl
end
mutual
theorem antiMap_degreeLE (e : Bool) (P : ℚ[X]) (n : ℕ) (hp : P.degree ≤ n) :
    (antiMap e P).degree ≤ 2 * n + 3 := by
  have hin : P ∈ Submodule.span ℚ (evenSeq '' Set.Iic n) := by
    rw [evenSeq.span_degreeLE (fun i hi => evenSeq_unit i)]
    exact Polynomial.mem_degreeLE.mpr hp
  have hsub : Submodule.span ℚ (evenSeq '' Set.Iic n) ≤
      (Polynomial.degreeLE ℚ (2 * n + 3)).comap (antiMap e) := by
    apply Submodule.span_le.mpr
    rintro p ⟨i, hi, rfl⟩
    change i ≤ n at hi
    change antiMap e (evenFactor i) ∈ Polynomial.degreeLE ℚ (2 * n + 3)
    rw [antiMap_basis, Polynomial.mem_degreeLE,
      degree_eq_natDegree (antiChoice_ne_zero e i), antiChoice_natDegree]
    exact_mod_cast (show 2 * i + 3 ≤ 2 * n + 3 by omega)
  exact Polynomial.mem_degreeLE.mp (hsub hin)
theorem bg:0=0:=rfl
end
mutual
theorem antiMap_degreeLT (e : Bool) (P : ℚ[X]) (n : ℕ) (hp : P.degree < n) :
    (antiMap e P).degree < 2 * n + 3 := by
  have hin : P ∈ Submodule.span ℚ (evenSeq '' Set.Iio n) := by
    rw [evenSeq.span_degreeLT (fun i hi => evenSeq_unit i)]
    exact Polynomial.mem_degreeLT.mpr hp
  have hsub : Submodule.span ℚ (evenSeq '' Set.Iio n) ≤
      (Polynomial.degreeLT ℚ (2 * n + 3)).comap (antiMap e) := by
    apply Submodule.span_le.mpr
    rintro p ⟨i, hi, rfl⟩
    change i < n at hi
    change antiMap e (evenFactor i) ∈ Polynomial.degreeLT ℚ (2 * n + 3)
    rw [antiMap_basis, Polynomial.mem_degreeLT,
      degree_eq_natDegree (antiChoice_ne_zero e i), antiChoice_natDegree]
    exact_mod_cast (show 2 * i + 3 < 2 * n + 3 by omega)
  exact Polynomial.mem_degreeLT.mp (hsub hin)
theorem bh:0=0:=rfl
end
mutual
theorem antiMap_topCoeff (e : Bool) (P : ℚ[X]) :
    (antiMap e P).coeff (2 * P.natDegree + 3) = P.leadingCoeff /
      (2 * (2 * P.natDegree + 2 : ℚ) * (2 * P.natDegree + 3)) := by
  by_cases hp : P = 0
  · simp [hp]
  have hmon := evenFactor_monic P.natDegree
  have hdeg : P.degree = (P.leadingCoeff • evenFactor P.natDegree).degree := by
    rw [smul_eq_C_mul, degree_C_mul (leadingCoeff_ne_zero.mpr hp),
      degree_eq_natDegree hmon.ne_zero, evenFactor_natDegree, degree_eq_natDegree hp]
  have hlead : P.leadingCoeff = (P.leadingCoeff • evenFactor P.natDegree).leadingCoeff := by
    rw [smul_eq_C_mul, leadingCoeff_mul, leadingCoeff_C, hmon.leadingCoeff, mul_one]
  have hlow := P.degree_sub_lt_left hdeg hp hlead
  have hzero : (antiMap e (P - P.leadingCoeff • evenFactor P.natDegree)).coeff
      (2 * P.natDegree + 3) = 0 := by
    apply coeff_eq_zero_of_degree_lt
    have ht := antiMap_degreeLT e (P - P.leadingCoeff • evenFactor P.natDegree)
      P.natDegree (by simpa only [degree_eq_natDegree hp] using hlow)
    simpa using ht
  have hc : (antiChoice e P.natDegree).coeff (2 * P.natDegree + 3) =
      (2 * (2 * P.natDegree + 2 : ℚ) * (2 * P.natDegree + 3))⁻¹ := by
    rw [← antiChoice_natDegree e P.natDegree, coeff_natDegree, antiChoice_leadingCoeff]
  rw [map_sub, map_smul, antiMap_basis, coeff_sub, coeff_smul, hc, smul_eq_mul,
    sub_eq_zero] at hzero
  simpa only [div_eq_mul_inv] using hzero
theorem bi:0=0:=rfl
end
mutual
theorem antiMap_natDegree (e : Bool) (P : ℚ[X]) (hp : P ≠ 0) :
    (antiMap e P).natDegree = 2 * P.natDegree + 3 := by
  have hd : (2 * (2 * P.natDegree + 2 : ℚ) * (2 * P.natDegree + 3)) ≠ 0 := by positivity
  have hc : (antiMap e P).coeff (2 * P.natDegree + 3) ≠ 0 := by
    rw [antiMap_topCoeff]
    exact div_ne_zero (leadingCoeff_ne_zero.mpr hp) hd
  exact le_antisymm (natDegree_le_iff_degree_le.mpr
    (antiMap_degreeLE e P P.natDegree (degree_le_natDegree (p := P))))
    (le_natDegree_of_ne_zero hc)
theorem bj:0=0:=rfl
end
mutual
theorem antiMap_leadingCoeff (e : Bool) (P : ℚ[X]) (hp : P ≠ 0) :
    (antiMap e P).leadingCoeff = P.leadingCoeff /
      (2 * (2 * P.natDegree + 2 : ℚ) * (2 * P.natDegree + 3)) := by
  rw [← coeff_natDegree, antiMap_natDegree e P hp, antiMap_topCoeff]
theorem bk:0=0:=rfl
end
end
end U4MapOddCentral
namespace U4MapMergePower
open Finset Polynomial
noncomputable section
mutual
theorem sum_range_even_odd {R : Type} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    (∑ k ∈ Finset.range (2 * n), f k) =
      ∑ r ∈ Finset.range n, (f (2 * r) + f (2 * r + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    abel
theorem aa:0=0:=rfl
end
def mergePower (a : ℕ) (u v : ℚ) : ℚ :=
  ∑ r ∈ Finset.range (a + 1), (Nat.choose (2 * a + 1) (2 * r) : ℚ) * u ^ (a - r) * v ^ r
mutual
theorem odd_power_merge (a : ℕ) (x y : ℚ) :
    (x + y) ^ (2 * a + 1) + (x - y) ^ (2 * a + 1) =
      2 * x * mergePower a (x ^ 2) (y ^ 2) := by
  have hadd : x + y = y + x := by ring
  have hsub : x - y = -y + x := by ring
  rw [hadd, hsub, add_pow, add_pow, ← Finset.sum_add_distrib]
  rw [show 2 * a + 1 + 1 = 2 * (a + 1) by omega, sum_range_even_odd]
  unfold mergePower
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hr' : r ≤ a := by have := Finset.mem_range.mp hr; omega
  have he : 2 * a + 1 - 2 * r = 2 * (a - r) + 1 := by omega
  have ho : 2 * a + 1 - (2 * r + 1) = 2 * (a - r) := by omega
  have hne : (-y) ^ (2 * r) = y ^ (2 * r) := by
    rw [pow_mul, neg_sq, ← pow_mul]
  have hno : (-y) ^ (2 * r + 1) = -(y ^ (2 * r + 1)) := by
    rw [pow_succ, hne, pow_succ]
    ring
  have hxe : x ^ (2 * a + 1 - 2 * r) = x * (x ^ 2) ^ (a - r) := by
    rw [he, pow_succ, pow_mul]
    ring
  rw [hne, hno, hxe, pow_mul y 2 r]
  ring
theorem ab:0=0:=rfl
end
end
end U4MapMergePower
namespace U4MapOddCentral
open Polynomial U4MapMergePower
noncomputable section
def innerEven (a : ℕ) : ℚ[X] :=
  C ((2 * (2 * a + 2 : ℚ) * (2 * a + 3))⁻¹) * evenFactor (a + 1)
def innerChoice (e : Bool) (a : ℕ) : ℚ[X] :=
  if e then innerEven a - C ((antiEven a).eval 1) else innerEven a
def innerMap (e : Bool) : ℚ[X] →ₗ[ℚ] ℚ[X] := evenBasis.constr ℚ (innerChoice e)
mutual
theorem innerMap_basis (e : Bool) (a : ℕ) : innerMap e (evenFactor a) = innerChoice e a := by
  rw [← evenBasis_apply]
  exact Module.Basis.constr_basis _ _ _ _
theorem bl:0=0:=rfl
end
mutual
theorem antiChoice_inner_eval (e : Bool) (a : ℕ) (x : ℚ) :
    (antiChoice e a).eval x = x * (innerChoice e a).eval (x ^ 2) := by
  cases e <;> simp only [antiChoice, innerChoice, Bool.false_eq_true, ite_false, ite_true,
    innerEven, antiEven, antiOdd, eval_sub, eval_mul, eval_C, eval_X, eval_comp, eval_pow] <;> ring
theorem bm:0=0:=rfl
end
mutual
theorem antiMap_inner_eval (e : Bool) (P : ℚ[X]) (x : ℚ) :
    (antiMap e P).eval x = x * (innerMap e P).eval (x ^ 2) := by
  have he : (aeval x).toLinearMap.comp (antiMap e) =
      x • ((aeval (x ^ 2)).toLinearMap.comp (innerMap e)) := by
    apply evenBasis.ext
    intro a
    rw [evenBasis_apply]
    change (antiMap e (evenFactor a)).eval x = x * (innerMap e (evenFactor a)).eval (x ^ 2)
    rw [antiMap_basis, innerMap_basis, antiChoice_inner_eval]
  exact LinearMap.congr_fun he P
theorem bn:0=0:=rfl
end
def mergeEval (R : ℚ[X]) (u v : ℚ) : ℚ :=
  ∑ a ∈ Finset.range (R.natDegree + 1), R.coeff a * mergePower a u v
mutual
theorem inner_merge_identity (R : ℚ[X]) (x y : ℚ) :
    (x + y) * R.eval ((x + y) ^ 2) + (x - y) * R.eval ((x - y) ^ 2) =
      2 * x * mergeEval R (x ^ 2) (y ^ 2) := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  unfold mergeEval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hp := odd_power_merge a x y
  rw [show ((x + y) ^ 2) ^ a = (x + y) ^ (2 * a) by rw [pow_mul],
    show ((x - y) ^ 2) ^ a = (x - y) ^ (2 * a) by rw [pow_mul]]
  calc
    _ = R.coeff a * ((x + y) ^ (2 * a + 1) + (x - y) ^ (2 * a + 1)) := by
      rw [pow_succ, pow_succ]
      ring
    _ = _ := by rw [hp]; ring
theorem bo:0=0:=rfl
end
mutual
theorem antiMap_merge_identity (e : Bool) (P : ℚ[X]) (x y : ℚ) :
    (antiMap e P).eval (x + y) + (antiMap e P).eval (x - y) =
      2 * x * mergeEval (innerMap e P) (x ^ 2) (y ^ 2) := by
  rw [antiMap_inner_eval, antiMap_inner_eval, inner_merge_identity]
theorem bp:0=0:=rfl
end
mutual
theorem innerMap_polynomial (e : Bool) (P : ℚ[X]) :
    antiMap e P = X * (innerMap e P).comp (X ^ 2) := by
  apply Polynomial.funext
  intro x
  simpa only [eval_mul, eval_X, eval_comp, eval_pow] using antiMap_inner_eval e P x
theorem bq:0=0:=rfl
end
mutual
theorem innerMap_ne_zero (e : Bool) (P : ℚ[X]) (hp : P ≠ 0) : innerMap e P ≠ 0 := by
  intro h
  have he := innerMap_polynomial e P
  rw [h, zero_comp, mul_zero] at he
  have hd := antiMap_natDegree e P hp
  rw [he, natDegree_zero] at hd
  omega
theorem br:0=0:=rfl
end
mutual
theorem innerMap_degree (e : Bool) (P : ℚ[X]) (hp : P ≠ 0) :
    (innerMap e P).natDegree = P.natDegree + 1 := by
  have hq := innerMap_ne_zero e P hp
  have hqc : ((innerMap e P).comp (X ^ 2)).leadingCoeff ≠ 0 := by
    rw [leadingCoeff_comp (by simp), (monic_X.pow 2).leadingCoeff, one_pow, mul_one]
    exact leadingCoeff_ne_zero.mpr hq
  have he := congrArg Polynomial.natDegree (innerMap_polynomial e P)
  rw [antiMap_natDegree e P hp, natDegree_X_mul (leadingCoeff_ne_zero.mp hqc),
    natDegree_comp] at he
  simp only [natDegree_X_pow] at he
  omega
theorem bt:0=0:=rfl
end
mutual
theorem innerMap_leadingCoeff (e : Bool) (P : ℚ[X]) (hp : P ≠ 0) :
    (innerMap e P).leadingCoeff = P.leadingCoeff /
      (2 * (2 * P.natDegree + 2 : ℚ) * (2 * P.natDegree + 3)) := by
  have hq := innerMap_ne_zero e P hp
  have he := congrArg Polynomial.leadingCoeff (innerMap_polynomial e P)
  rw [antiMap_leadingCoeff e P hp, leadingCoeff_mul, leadingCoeff_X,
    leadingCoeff_comp (by simp), one_mul] at he
  simpa only [leadingCoeff_pow, leadingCoeff_X, one_pow, mul_one] using he.symm
theorem bu:0=0:=rfl
end
end
end U4MapOddCentral
namespace U4MapDoubleSeries
open PowerSeries
abbrev S := PowerSeries ℚ
abbrev B := PowerSeries S
noncomputable section
def z : B := PowerSeries.X
def w : B := PowerSeries.C PowerSeries.X
def inZ : S →+* B := PowerSeries.map PowerSeries.C
def inW : S →+* B := PowerSeries.C
def coeff2 (n m : ℕ) (F : B) : ℚ := PowerSeries.coeff m (PowerSeries.coeff n F)
mutual
theorem ext (F G : B) (h : ∀ n m, coeff2 n m F = coeff2 n m G) : F = G := by
  apply PowerSeries.ext
  intro n
  apply PowerSeries.ext
  intro m
  exact h n m
theorem aa:0=0:=rfl
end
mutual
@[simp] theorem coeff2_inZ (F : S) (n m : ℕ) :
    coeff2 n m (inZ F) = if m = 0 then PowerSeries.coeff n F else 0 := by
  simp [coeff2, inZ, PowerSeries.coeff_C]
theorem ab:0=0:=rfl
end
mutual
@[simp] theorem coeff2_inW (F : S) (n m : ℕ) :
    coeff2 n m (inW F) = if n = 0 then PowerSeries.coeff m F else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [coeff2, inW]
  · simp [coeff2, inW, hn, PowerSeries.coeff_C]
theorem ac:0=0:=rfl
end
def DD (F : S) : B := PowerSeries.mk (fun n => PowerSeries.mk
  (fun m => if n = 0 ∨ m = 0 then 0 else PowerSeries.coeff (n + m) F))
mutual
@[simp] theorem coeff2_DD (F : S) (n m : ℕ) :
    coeff2 n m (DD F) = if n = 0 ∨ m = 0 then 0 else PowerSeries.coeff (n + m) F := by
  simp only [coeff2, DD, PowerSeries.coeff_mk]
theorem ad:0=0:=rfl
end
@[simp] abbrev coeff2_z_mul_zero (F : B) (m : ℕ) : coeff2 0 m (z * F) = 0 := by
  simp [coeff2, z]
mutual
@[simp] theorem coeff2_z_mul_succ (F : B) (n m : ℕ) :
    coeff2 (n + 1) m (z * F) = coeff2 n m F := by
  simp only [coeff2, z, PowerSeries.coeff_succ_X_mul]
theorem ae:0=0:=rfl
end
mutual
@[simp] theorem coeff2_w_mul_zero (F : B) (n : ℕ) : coeff2 n 0 (w * F) = 0 := by
  simp [coeff2, w, PowerSeries.coeff_C_mul]
theorem af:0=0:=rfl
end
mutual
@[simp] theorem coeff2_w_mul_succ (F : B) (n m : ℕ) :
    coeff2 n (m + 1) (w * F) = coeff2 n m F := by
  simp only [coeff2, w, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
theorem ag:0=0:=rfl
end
mutual
@[simp] theorem coeff2_sub (F G : B) (n m : ℕ) :
    coeff2 n m (F - G) = coeff2 n m F - coeff2 n m G := by
  simp [coeff2]
theorem ah:0=0:=rfl
end
mutual
theorem DD_difference (F : S) (h0 : PowerSeries.coeff 0 F = 0) :
    (z - w) * DD F = w * inZ F - z * inW F := by
  rw [sub_mul]
  apply ext
  intro n m
  cases n with
  | zero => cases m <;> simp [h0]
  | succ n =>
    cases m with
    | zero => simp [h0]
    | succ m =>
      simp only [coeff2_sub, coeff2_z_mul_succ, coeff2_w_mul_succ,
        coeff2_DD, coeff2_inZ, coeff2_inW]
      cases n <;> cases m <;> simp [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
theorem ai:0=0:=rfl
end
def diag : B := PowerSeries.mk (fun n => if n = 0 then 0 else PowerSeries.X ^ n)
mutual
@[simp] theorem coeff2_diag (n m : ℕ) :
    coeff2 n m diag = if n = m ∧ n ≠ 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [coeff2, diag]
  · simp [coeff2, diag, hn, PowerSeries.coeff_X_pow, eq_comm]
theorem aj:0=0:=rfl
end
mutual
theorem diag_geometric : (1 - z * w) * diag = z * w := by
  rw [sub_mul, one_mul, mul_assoc]
  apply ext
  intro n m
  cases n with
  | zero => simp
  | succ n =>
    cases m with
    | zero =>
      simp only [coeff2_sub, coeff2_diag, coeff2_z_mul_succ, coeff2_w_mul_zero]
      simp only [coeff2, w, PowerSeries.coeff_C]
      cases n <;> simp
    | succ m =>
      simp only [coeff2_sub, coeff2_z_mul_succ, coeff2_w_mul_succ, coeff2_diag]
      simp only [coeff2, w, PowerSeries.coeff_C]
      by_cases h : n = m
      · subst m
        cases n <;> simp [PowerSeries.coeff_X]
      · cases n <;> cases m <;> simp_all [PowerSeries.coeff_X] <;> omega
theorem ak:0=0:=rfl
end
end
end U4MapDoubleSeries
namespace U4MapTutteMergeRing
variable {R : Type} [CommRing R]
mutual
theorem changed_difference (x y z w : R)
    (hx : x * (1 + z ^ 2) = z) (hy : y * (1 + w ^ 2) = w) :
    (x - y) * (1 + z ^ 2) * (1 + w ^ 2) = (z - w) * (1 - z * w) := by
  linear_combination (1 + w ^ 2) * hx - (1 + z ^ 2) * hy
theorem aa:0=0:=rfl
end
mutual
theorem transformed_DD (x y z w Jz Jw az aw V : R)
    (hx : x * (1 + z ^ 2) = z) (hy : y * (1 + w ^ 2) = w)
    (hv : (x - y) * V = x * y * (x * (1 + z ^ 2) * Jz * az -
      y * (1 + w ^ 2) * Jw * aw)) :
    (z - w) * (1 - z * w) * V = z * w * (z * Jz * az - w * Jw * aw) := by
  rw [← changed_difference x y z w hx hy]
  calc
    _ = (1 + z ^ 2) * (1 + w ^ 2) * ((x - y) * V) := by ring
    _ = (1 + z ^ 2) * (1 + w ^ 2) *
        (x * y * (x * (1 + z ^ 2) * Jz * az - y * (1 + w ^ 2) * Jw * aw)) := by rw [hv]
    _ = (x * (1 + z ^ 2)) * (y * (1 + w ^ 2)) *
        (x * (1 + z ^ 2) * Jz * az - y * (1 + w ^ 2) * Jw * aw) := by ring
    _ = _ := by rw [hx, hy]
theorem ab:0=0:=rfl
end
mutual
theorem geometric_square (z J : R) (hj : (1 - z ^ 2) * J = 1) :
    (1 - z ^ 2) * J ^ 2 = J := by
  linear_combination J * hj
theorem ac:0=0:=rfl
end
mutual
theorem signed_merge_clear (z w Jz Jw az aw : R)
    (hjz : (1 - z ^ 2) * Jz = 1) (hjw : (1 - w ^ 2) * Jw = 1) :
    (1 - z * w) * (w * (z ^ 2 * az * Jz ^ 2) - z * (w ^ 2 * aw * Jw ^ 2)) +
      (z - w) * z * w * (z ^ 2 * az * Jz ^ 2 - w ^ 2 * aw * Jw ^ 2) =
    z * w * (z * Jz * az - w * Jw * aw) +
      2 * (z ^ 2 * az * Jz ^ 2) * z * w * (z - w) := by
  have h1 := geometric_square z Jz hjz
  have h2 := geometric_square w Jw hjw
  linear_combination z ^ 2 * w * az * h1 - z * w ^ 2 * aw * h2
theorem ad:0=0:=rfl
end
mutual
theorem merge_transfer [IsDomain R] (x y z w Jz Jw az aw DD diag V : R)
    (hz : z - w ≠ 0) (hw : 1 - z * w ≠ 0)
    (hjz : (1 - z ^ 2) * Jz = 1) (hjw : (1 - w ^ 2) * Jw = 1)
    (hx : x * (1 + z ^ 2) = z) (hy : y * (1 + w ^ 2) = w)
    (hdd : (z - w) * DD = w * (z ^ 2 * az * Jz ^ 2) - z * (w ^ 2 * aw * Jw ^ 2))
    (hd : (1 - z * w) * diag = z * w)
    (hv : (x - y) * V = x * y * (x * (1 + z ^ 2) * Jz * az -
      y * (1 + w ^ 2) * Jw * aw)) :
    DD + diag * (z ^ 2 * az * Jz ^ 2 - w ^ 2 * aw * Jw ^ 2) =
      V + 2 * (z ^ 2 * az * Jz ^ 2) * diag := by
  apply mul_left_cancel₀ (mul_ne_zero hz hw)
  calc
    _ = (1 - z * w) * ((z - w) * DD) + (z - w) * ((1 - z * w) * diag) *
        (z ^ 2 * az * Jz ^ 2 - w ^ 2 * aw * Jw ^ 2) := by ring
    _ = (1 - z * w) * (w * (z ^ 2 * az * Jz ^ 2) - z * (w ^ 2 * aw * Jw ^ 2)) +
        (z - w) * z * w * (z ^ 2 * az * Jz ^ 2 - w ^ 2 * aw * Jw ^ 2) := by rw [hdd, hd]; ring
    _ = z * w * (z * Jz * az - w * Jw * aw) +
        2 * (z ^ 2 * az * Jz ^ 2) * z * w * (z - w) := signed_merge_clear _ _ _ _ _ _ hjz hjw
    _ = (z - w) * (1 - z * w) * V +
        2 * (z ^ 2 * az * Jz ^ 2) * ((1 - z * w) * diag) * (z - w) := by
      rw [transformed_DD _ _ _ _ _ _ _ _ _ hx hy hv, hd]
      ring
    _ = _ := by ring
theorem ae:0=0:=rfl
end
end U4MapTutteMergeRing
namespace U4MapBoundary
open Polynomial Equiv U4MapMatching U4MapRootCut
noncomputable section
def Darts : List ℕ → Type
  | [] => PEmpty
  | n :: l => Fin n ⊕ Darts l
instance finiteDarts (l : List ℕ) : Finite (Darts l) := by
  induction l with
  | nil => exact inferInstanceAs (Finite PEmpty)
  | cons n l ih => exact inferInstanceAs (Finite (Fin n ⊕ Darts l))
noncomputable instance fintypeDarts (l : List ℕ) : Fintype (Darts l) := Fintype.ofFinite _
noncomputable instance decidableEqDarts (l : List ℕ) : DecidableEq (Darts l) := Classical.decEq _
def rotation : (l : List ℕ) → Perm (Darts l)
  | [] => Equiv.refl _
  | n :: l => Equiv.sumCongr (finRotate n) (rotation l)
structure RotationEquiv (l l' : List ℕ) where
  equiv : Darts l ≃ Darts l'
  intertwine : ∀ x, equiv (rotation l x) = rotation l' (equiv x)
def RotationEquiv.refl (l : List ℕ) : RotationEquiv l l := ⟨Equiv.refl _, fun _ => rfl⟩
def RotationEquiv.trans {l l' l'' : List ℕ}
    (e : RotationEquiv l l') (f : RotationEquiv l' l'') : RotationEquiv l l'' :=
  ⟨e.equiv.trans f.equiv, fun x => by
    change f.equiv (e.equiv (rotation l x)) = _
    rw [e.intertwine, f.intertwine]
    rfl⟩
def RotationEquiv.cons (n : ℕ) {l l' : List ℕ} (e : RotationEquiv l l') :
    RotationEquiv (n :: l) (n :: l') :=
  ⟨Equiv.sumCongr (Equiv.refl _) e.equiv, fun x => by
    cases x with
    | inl s => rfl
    | inr x => exact congrArg Sum.inr (e.intertwine x)⟩
def swapHeads (n m : ℕ) (l : List ℕ) :
    Darts (n :: m :: l) ≃ Darts (m :: n :: l) :=
  (Equiv.sumAssoc _ _ _).symm.trans
    ((Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)).trans (Equiv.sumAssoc _ _ _))
def RotationEquiv.swap (n m : ℕ) (l : List ℕ) :
    RotationEquiv (n :: m :: l) (m :: n :: l) :=
  ⟨swapHeads n m l, fun x => by
    cases x with
    | inl s => rfl
    | inr x => cases x <;> rfl⟩
def rawMoment (l : List ℕ) : ℚ[X] := moment (rotation l)
def moment (l : List ℕ) : ℚ[X] := X ^ l.count 0 * rawMoment l
end
end U4MapBoundary
namespace U4MapClosedCycles
open Equiv
variable {α : Type} [Finite α]
noncomputable section
mutual
theorem sameCycle_pred (f : Perm α) (P : α → Prop) (hP : ∀ x, P (f x) ↔ P x)
    {x y : α} (h : f.SameCycle x y) : P x ↔ P y := by
  obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, hP]
    exact ih
theorem aa:0=0:=rfl
end
def insidePerm (f : Perm α) (P : α → Prop) (hP : ∀ x, P (f x) ↔ P x) : Perm {x // P x} :=
  f.subtypePerm hP
def outsidePerm (f : Perm α) (P : α → Prop) (hP : ∀ x, P (f x) ↔ P x) : Perm {x // ¬ P x} :=
  f.subtypePerm (fun x => not_congr (hP x))
def tag (f : Perm α) (P : α → Prop) (hP : ∀ x, P (f x) ↔ P x) (x : α) :
    Quotient (Perm.SameCycle.setoid (insidePerm f P hP)) ⊕
      Quotient (Perm.SameCycle.setoid (outsidePerm f P hP)) :=
  by
    classical
    exact if hx : P x then Sum.inl (Quotient.mk _ ⟨x,hx⟩) else Sum.inr (Quotient.mk _ ⟨x,hx⟩)
mutual
theorem tag_iff (f : Perm α) (P : α → Prop) (hP : ∀ x, P (f x) ↔ P x) (x y : α) :
    f.SameCycle x y ↔ tag f P hP x = tag f P hP y := by
  classical
  by_cases hx : P x
  · by_cases hy : P y
    · simp only [tag, dif_pos hx, dif_pos hy, Sum.inl.injEq]
      exact ⟨fun h => Quotient.sound (Perm.sameCycle_subtypePerm.mpr h),
        fun h => Perm.sameCycle_subtypePerm.mp (Quotient.exact h)⟩
    · simp only [tag, dif_pos hx, dif_neg hy, Sum.inl_ne_inr, iff_false]
      intro h
      exact hy ((sameCycle_pred f P hP h).mp hx)
  · by_cases hy : P y
    · simp only [tag, dif_neg hx, dif_pos hy, Sum.inr_ne_inl, iff_false]
      intro h
      exact hx ((sameCycle_pred f P hP h).mpr hy)
    · simp only [tag, dif_neg hx, dif_neg hy, Sum.inr.injEq]
      exact ⟨fun h => Quotient.sound (Perm.sameCycle_subtypePerm.mpr h),
        fun h => Perm.sameCycle_subtypePerm.mp (Quotient.exact h)⟩
theorem ab:0=0:=rfl
end
def cyclesEquiv (f : Perm α) (P : α → Prop) (hP : ∀ x, P (f x) ↔ P x) :
    Quotient (Perm.SameCycle.setoid f) ≃
      Quotient (Perm.SameCycle.setoid (insidePerm f P hP)) ⊕
        Quotient (Perm.SameCycle.setoid (outsidePerm f P hP)) :=
  Equiv.ofBijective
    (Quotient.lift (tag f P hP) (fun x y h => (tag_iff f P hP x y).mp h)) (by
      constructor
      · intro q r h
        induction q using Quotient.inductionOn with
        | h x =>
          induction r using Quotient.inductionOn with
          | h y => exact Quotient.sound ((tag_iff f P hP x y).mpr h)
      · intro q
        cases q with
        | inl q =>
          induction q using Quotient.inductionOn with
          | h x => exact ⟨Quotient.mk _ x.val, by simp [tag, x.2]⟩
        | inr q =>
          induction q using Quotient.inductionOn with
          | h x => exact ⟨Quotient.mk _ x.val, by simp [tag, x.2]⟩)
mutual
theorem cycles_add (f : Perm α) (P : α → Prop) (hP : ∀ x, P (f x) ↔ P x) :
    Nat.card (Quot f.SameCycle) = Nat.card (Quot (insidePerm f P hP).SameCycle) +
      Nat.card (Quot (outsidePerm f P hP).SameCycle) := by
  change Nat.card (Quotient (Perm.SameCycle.setoid f)) = _
  rw [Nat.card_congr (cyclesEquiv f P hP), Nat.card_sum]
  rfl
theorem ac:0=0:=rfl
end
end
end U4MapClosedCycles
namespace U4MapConnectedTutte
noncomputable section
def splits : List ℕ → List (List ℕ × List ℕ)
  | [] => [([], [])]
  | n :: l => (splits l).map (fun p => (n :: p.1, p.2)) ++
      (splits l).map (fun p => (p.1, n :: p.2))
mutual
theorem splits_sum {l a b : List ℕ} (h : (a,b) ∈ splits l) : a.sum + b.sum = l.sum := by
  induction l generalizing a b with
  | nil =>
    simp only [splits, List.mem_singleton, Prod.mk.injEq] at h
    rw [h.1, h.2]
    rfl
  | cons n l ih =>
    simp only [splits, List.mem_append, List.mem_map] at h
    rcases h with ⟨p,hp,he⟩ | ⟨p,hp,he⟩
    · cases he
      have hs := ih hp
      simp only [List.sum_cons]
      omega
    · cases he
      have hs := ih hp
      simp only [List.sum_cons]
      omega
theorem aa:0=0:=rfl
end
variable {R : Type} [CommSemiring R]
def mergeSource (C : List ℕ → R) (n : ℕ) (l : List ℕ) : R :=
  ∑ i : Fin l.length, (l[i.val] : R) * C ((n + l[i.val] - 2) :: l.eraseIdx i.val)
def splitSource (C : List ℕ → R) (a b : ℕ) (l : List ℕ) : R :=
  ((splits l).map (fun p => C (a :: p.1) * C (b :: p.2))).sum
def loopSource (C : List ℕ → R) (q : R) (n : ℕ) (l : List ℕ) : R :=
  ∑ a ∈ Finset.range (n - 1),
    (q * C (a :: (n - a - 2) :: l) + splitSource C a (n - a - 2) l)
structure System (q : R) (C : List ℕ → R) : Prop where
  empty : C [] = 0
  zero (l : List ℕ) : C (0 :: l) = if l = [] then 1 else 0
  step (n : ℕ) (l : List ℕ) (hn : 0 < n) :
    C (n :: l) = mergeSource C n l + loopSource C q n l
mutual
theorem unique {q : R} {C D : List ℕ → R} (hC : System q C) (hD : System q D) : C = D := by
  classical
  have H : ∀ N l, l.sum = N → C l = D l := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro l hsum
      have low : ∀ t : List ℕ, t.sum < N → C t = D t := by
        intro t ht
        exact ih t.sum ht t rfl
      cases l with
      | nil => rw [hC.empty, hD.empty]
      | cons n l =>
        by_cases hn0 : n = 0
        · subst n
          rw [hC.zero, hD.zero]
        · have hn : 0 < n := Nat.pos_of_ne_zero hn0
          rw [hC.step n l hn, hD.step n l hn]
          apply congrArg₂ (· + ·)
          · unfold mergeSource
            apply Finset.sum_congr rfl
            intro i hi
            by_cases hm : l[i.val] = 0
            · simp [hm]
            · have hmpos : 0 < l[i.val] := Nat.pos_of_ne_zero hm
              have hs := (List.getElem_cons_eraseIdx_perm i.isLt).sum_eq
              have ht : ((n + l[i.val] - 2) :: l.eraseIdx i.val).sum < N := by
                simp only [List.sum_cons] at hs hsum ⊢
                omega
              rw [low _ ht]
          · unfold loopSource
            apply Finset.sum_congr rfl
            intro a ha
            have ha' := Finset.mem_range.mp ha
            have ht : (a :: (n - a - 2) :: l).sum < N := by
              simp only [List.sum_cons] at hsum ⊢
              omega
            rw [low _ ht]
            congr 1
            unfold splitSource
            apply congrArg List.sum
            apply List.map_congr_left
            intro p hp
            obtain ⟨l1,l2⟩ := p
            have hs := splits_sum hp
            have h1 : (a :: l1).sum < N := by
              simp only [List.sum_cons] at hsum ⊢
              omega
            have h2 : ((n - a - 2) :: l2).sum < N := by
              simp only [List.sum_cons] at hsum ⊢
              omega
            rw [low _ h1, low _ h2]
  funext l
  exact H l.sum l rfl
theorem ab:0=0:=rfl
end
end
end U4MapConnectedTutte
namespace U4MapTwoRoots
variable {I : Type}
def bridge (R : I → I → Prop) (r s : I) (i j : I) : Prop := R i j ∨ i = r ∧ j = s
mutual
theorem old_to_bridge (R : I → I → Prop) (r s : I) {i j : I}
    (h : Relation.EqvGen R i j) : Relation.EqvGen (bridge R r s) i j := by
  induction h with
  | rel a b h => exact .rel _ _ (Or.inl h)
  | refl a => exact .refl _
  | symm a b h ih => exact .symm _ _ ih
  | trans a b c h1 h2 ih1 ih2 => exact .trans _ _ _ ih1 ih2
theorem aa:0=0:=rfl
end
mutual
theorem cover_preserved (R : I → I → Prop) (r s a b : I) (h : bridge R r s a b) :
    (Relation.EqvGen R r a ∨ Relation.EqvGen R s a) ↔
      (Relation.EqvGen R r b ∨ Relation.EqvGen R s b) := by
  rcases h with h | ⟨rfl,rfl⟩
  · constructor
    · rintro (hr | hs)
      · exact Or.inl (.trans _ _ _ hr (.rel _ _ h))
      · exact Or.inr (.trans _ _ _ hs (.rel _ _ h))
    · rintro (hr | hs)
      · exact Or.inl (.trans _ _ _ hr (.symm _ _ (.rel _ _ h)))
      · exact Or.inr (.trans _ _ _ hs (.symm _ _ (.rel _ _ h)))
  · exact iff_of_true (Or.inl (.refl _)) (Or.inr (.refl _))
theorem ab:0=0:=rfl
end
mutual
theorem bridge_cover (R : I → I → Prop) (r s i : I)
    (h : Relation.EqvGen (bridge R r s) r i) :
    Relation.EqvGen R r i ∨ Relation.EqvGen R s i := by
  have hp : ∀ a b, Relation.EqvGen (bridge R r s) a b →
      ((Relation.EqvGen R r a ∨ Relation.EqvGen R s a) ↔
        (Relation.EqvGen R r b ∨ Relation.EqvGen R s b)) := by
    intro a b hab
    induction hab with
    | rel a b hab => exact cover_preserved R r s a b hab
    | refl a => exact Iff.rfl
    | symm a b hab ih => exact ih.symm
    | trans a b c hab hbc ih1 ih2 => exact ih1.trans ih2
  exact (hp r i h).mp (Or.inl (.refl _))
theorem ac:0=0:=rfl
end
end U4MapTwoRoots
namespace U4MapRelationTransport
variable {I J : Type}
mutual
theorem push_path (R : I → I → Prop) (T : J → J → Prop) (f : I → J)
    (he : ∀ i j, R i j → Relation.EqvGen T (f i) (f j))
    {i j : I} (h : Relation.EqvGen R i j) : Relation.EqvGen T (f i) (f j) := by
  induction h with
  | rel i j h => exact he i j h
  | refl i => exact .refl _
  | symm i j h ih => exact .symm _ _ ih
  | trans i j k h1 h2 ih1 ih2 => exact .trans _ _ _ ih1 ih2
theorem aa:0=0:=rfl
end
mutual
theorem lift_path (R : I → I → Prop) (T : J → J → Prop) (f : J → I)
    (hf : Function.Surjective f)
    (hfib : ∀ u v, f u = f v → Relation.EqvGen T u v)
    (he : ∀ i j, R i j → ∀ u v, f u = i → f v = j → Relation.EqvGen T u v)
    {i j : I} (h : Relation.EqvGen R i j) :
    ∀ u v, f u = i → f v = j → Relation.EqvGen T u v := by
  induction h with
  | rel i j h => exact he i j h
  | refl i => intro u v hu hv; exact hfib u v (hu.trans hv.symm)
  | symm i j h ih => intro u v hu hv; exact .symm _ _ (ih v u hv hu)
  | trans i j k h1 h2 ih1 ih2 =>
    intro u v hu hv
    obtain ⟨w,hw⟩ := hf j
    exact .trans _ _ _ (ih1 u w hu hw) (ih2 w v hw hv)
theorem ab:0=0:=rfl
end
mutual
theorem root_connected_iff (R : I → I → Prop) (T : J → J → Prop) (f : J → I)
    (hf : Function.Surjective f) (r : J)
    (hfib : ∀ u v, f u = f v → Relation.EqvGen T u v)
    (hlift : ∀ i j, R i j → ∀ u v, f u = i → f v = j → Relation.EqvGen T u v)
    (hpush : ∀ u v, T u v → Relation.EqvGen R (f u) (f v)) :
    (∀ i, Relation.EqvGen R (f r) i) ↔ (∀ j, Relation.EqvGen T r j) := by
  constructor
  · intro h j
    exact lift_path R T f hf hfib hlift (h (f j)) r j rfl rfl
  · intro h i
    obtain ⟨j,rfl⟩ := hf i
    exact push_path T R f hpush (h j)
theorem ac:0=0:=rfl
end
end U4MapRelationTransport
namespace U4MapComponents
open U4MapMatching
variable {α I : Type} [DecidableEq I] [Fintype I]
noncomputable section
abbrev Side (label : α → I) (S : Finset I) := {x : α // label x ∈ S}
abbrev Other (label : α → I) (S : Finset I) := {x : α // label x ∉ S}
def Closed (label : α → I) (S : Finset I) (M : Matching α) : Prop :=
  ∀ x, label (M x) ∈ S ↔ label x ∈ S
def restrictLeft (label : α → I) (S : Finset I) (M : Matching α) (hc : Closed label S M) :
    Matching (Side label S) where
  toFun x := ⟨M x, (hc x).mpr x.2⟩
  involutive x := Subtype.ext (M.involutive x.val)
  noFixed x h := M.noFixed x.val (congrArg Subtype.val h)
def restrictRight (label : α → I) (S : Finset I) (M : Matching α) (hc : Closed label S M) :
    Matching (Other label S) where
  toFun x := ⟨M x, (not_congr (hc x)).mpr x.2⟩
  involutive x := Subtype.ext (M.involutive x.val)
  noFixed x h := M.noFixed x.val (congrArg Subtype.val h)
def glueFun (label : α → I) (S : Finset I)
    (P : Matching (Side label S)) (Q : Matching (Other label S)) (x : α) : α :=
  if hx : label x ∈ S then (P ⟨x, hx⟩).val else (Q ⟨x, hx⟩).val
mutual
theorem glueFun_left (label : α → I) (S : Finset I)
    (P : Matching (Side label S)) (Q : Matching (Other label S))
    (x : α) (hx : label x ∈ S) : glueFun label S P Q x = (P ⟨x, hx⟩).val := by
  simp only [glueFun, dif_pos hx]
theorem aa:0=0:=rfl
end
mutual
theorem glueFun_right (label : α → I) (S : Finset I)
    (P : Matching (Side label S)) (Q : Matching (Other label S))
    (x : α) (hx : label x ∉ S) : glueFun label S P Q x = (Q ⟨x, hx⟩).val := by
  simp only [glueFun, dif_neg hx]
theorem ab:0=0:=rfl
end
def glue (label : α → I) (S : Finset I)
    (P : Matching (Side label S)) (Q : Matching (Other label S)) : Matching α where
  toFun := glueFun label S P Q
  involutive x := by
    by_cases hx : label x ∈ S
    · rw [glueFun_left label S P Q x hx,
        glueFun_left label S P Q (P ⟨x, hx⟩).val (P ⟨x, hx⟩).2]
      exact congrArg Subtype.val (P.involutive ⟨x, hx⟩)
    · rw [glueFun_right label S P Q x hx,
        glueFun_right label S P Q (Q ⟨x, hx⟩).val (Q ⟨x, hx⟩).2]
      exact congrArg Subtype.val (Q.involutive ⟨x, hx⟩)
  noFixed x := by
    by_cases hx : label x ∈ S
    · rw [glueFun_left label S P Q x hx]
      intro h
      exact P.noFixed ⟨x, hx⟩ (Subtype.ext h)
    · rw [glueFun_right label S P Q x hx]
      intro h
      exact Q.noFixed ⟨x, hx⟩ (Subtype.ext h)
mutual
theorem glue_closed (label : α → I) (S : Finset I)
    (P : Matching (Side label S)) (Q : Matching (Other label S)) :
    Closed label S (glue label S P Q) := by
  intro x
  change label (glueFun label S P Q x) ∈ S ↔ _
  by_cases hx : label x ∈ S
  · rw [glueFun_left label S P Q x hx]
    exact iff_of_true (P ⟨x, hx⟩).2 hx
  · rw [glueFun_right label S P Q x hx]
    exact iff_of_false (Q ⟨x, hx⟩).2 hx
theorem ac:0=0:=rfl
end
mutual
theorem glue_restrict (label : α → I) (S : Finset I) (M : Matching α) (hc : Closed label S M) :
    glue label S (restrictLeft label S M hc) (restrictRight label S M hc) = M := by
  apply U4MapMatching.ext
  intro x
  change glueFun label S _ _ x = M x
  by_cases hx : label x ∈ S
  · rw [glueFun_left label S _ _ x hx]
    rfl
  · rw [glueFun_right label S _ _ x hx]
    rfl
theorem ad:0=0:=rfl
end
def Link (label : α → I) (M : Matching α) (i j : I) : Prop :=
  ∃ x, label x = i ∧ label (M x) = j
def component (label : α → I) (root : I) (M : Matching α) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => Relation.EqvGen (Link label M) root i)
mutual
theorem mem_component (label : α → I) (root : I) (M : Matching α) (i : I) :
    i ∈ component label root M ↔ Relation.EqvGen (Link label M) root i := by
  classical
  simp only [component, Finset.mem_filter, Finset.mem_univ, true_and]
theorem ae:0=0:=rfl
end
abbrev root_mem_component (label : α → I) (root : I) (M : Matching α) :
    root ∈ component label root M :=
  (mem_component label root M root).mpr (.refl root)
mutual
theorem component_closed (label : α → I) (root : I) (M : Matching α) :
    Closed label (component label root M) M := by
  intro x
  simp only [mem_component]
  have he : Relation.EqvGen (Link label M) (label x) (label (M x)) :=
    .rel _ _ ⟨x, rfl, rfl⟩
  exact ⟨fun h => .trans _ _ _ h (.symm _ _ he), fun h => .trans _ _ _ h he⟩
theorem af:0=0:=rfl
end
mutual
theorem eqvGen_preserves {β : Type} (R : β → β → Prop) (P : β → Prop)
    (hR : ∀ a b, R a b → (P a ↔ P b)) {a b : β} (h : Relation.EqvGen R a b) :
    P a ↔ P b := by
  induction h with
  | rel a b hab => exact hR a b hab
  | refl a => exact Iff.rfl
  | symm a b hab ih => exact ih.symm
  | trans a b c hab hbc ih1 ih2 => exact ih1.trans ih2
theorem ag:0=0:=rfl
end
mutual
theorem lift_eqvGen {β : Type} (R T : β → β → Prop) (P : β → Prop)
    (hR : ∀ a b, R a b → (P a ↔ P b))
    (hT : ∀ a b, P a → R a b → Relation.EqvGen T a b)
    {a b : β} (h : Relation.EqvGen R a b) (ha : P a) : Relation.EqvGen T a b := by
  induction h with
  | rel a b hab => exact hT a b ha hab
  | refl a => exact .refl _
  | symm a b hab ih =>
    exact .symm _ _ (ih ((eqvGen_preserves R P hR hab).mpr ha))
  | trans a b c hab hbc ih1 ih2 =>
    exact .trans _ _ _ (ih1 ha) (ih2 ((eqvGen_preserves R P hR hab).mp ha))
theorem ah:0=0:=rfl
end
mutual
theorem closed_link (label : α → I) (S : Finset I) (M : Matching α) (hc : Closed label S M)
    (a b : I) (h : Link label M a b) : a ∈ S ↔ b ∈ S := by
  obtain ⟨x, hx, hMx⟩ := h
  rw [← hx, ← hMx]
  exact (hc x).symm
theorem ai:0=0:=rfl
end
mutual
theorem restricted_link_iff (label : α → I) (S : Finset I) (M : Matching α)
    (hc : Closed label S M) (a b : I) (ha : a ∈ S) :
    Link (fun x : Side label S => label x.val) (restrictLeft label S M hc) a b ↔
      Link label M a b := by
  constructor
  · rintro ⟨x, hx, hMx⟩
    exact ⟨x.val, hx, hMx⟩
  · rintro ⟨x, hx, hMx⟩
    exact ⟨⟨x, hx ▸ ha⟩, hx, hMx⟩
theorem aj:0=0:=rfl
end
mutual
theorem component_restrict_reach (label : α → I) (root : I) (M : Matching α)
    (i : I) (hi : i ∈ component label root M) :
    Relation.EqvGen (Link (fun x : Side label (component label root M) => label x.val)
      (restrictLeft label (component label root M) M (component_closed label root M))) root i := by
  apply lift_eqvGen (Link label M) _ (fun a => a ∈ component label root M)
    (closed_link label _ M (component_closed label root M)) ?_
    ((mem_component label root M i).mp hi) (root_mem_component label root M)
  intro a b ha hab
  exact .rel _ _ ((restricted_link_iff label _ M (component_closed label root M) a b ha).mpr hab)
theorem ak:0=0:=rfl
end
end
end U4MapComponents
namespace U4MapLoopConnectivity
open Equiv U4MapMatching U4MapComponents U4MapLoopCoordinates U4MapRootCut
  U4MapTwoRoots U4MapRelationTransport
variable {β I : Type}
noncomputable section
def vertexLabel (L : β → I) {n : ℕ} : Fin n ⊕ β → Option I
  | Sum.inl _ => none
  | Sum.inr y => some (L y)
def cutMatching (n : ℕ) (hn : 2 ≤ n) (k : Fin (n - 1))
    (M : Matching (Fin n ⊕ β)) (h : M (rootDart n hn) = partnerDart n hn k) :
    Matching (Fin k.val ⊕ (Fin (n - k.val - 2) ⊕ β)) :=
  relabelMatching (loopEquiv n hn k) (restrict M h)
mutual
theorem cutMatching_inv (n : ℕ) (hn : 2 ≤ n) (k : Fin (n - 1))
    (M : Matching (Fin n ⊕ β)) (h : M (rootDart n hn) = partnerDart n hn k)
    (y : Fin k.val ⊕ (Fin (n - k.val - 2) ⊕ β)) :
    (loopInv n hn k (cutMatching n hn k M h y)).val = M (loopInv n hn k y).val := by
  let e := loopEquiv (β := β) n hn k
  change (e.symm (e (restrict M h (e.symm y)))).val = M (e.symm y).val
  rw [e.symm_apply_apply]
  rfl
theorem aa:0=0:=rfl
end
mutual
theorem label_inv (L : β → I) (n : ℕ) (hn : 2 ≤ n) (k : Fin (n - 1))
    (y : Fin k.val ⊕ (Fin (n - k.val - 2) ⊕ β)) :
    vertexLabel L (loopInv n hn k y).val =
      Option.join (vertexLabel (vertexLabel L) y) := by
  cases y with
  | inl t => rfl
  | inr y => cases y <;> rfl
theorem ab:0=0:=rfl
end
abbrev join_surjective : Function.Surjective (Option.join : Option (Option I) → Option I) :=
  fun i => ⟨some i,rfl⟩
mutual
theorem join_fiber (R : Option (Option I) → Option (Option I) → Prop)
    (u v : Option (Option I)) (h : Option.join u = Option.join v) :
    Relation.EqvGen (bridge R none (some none)) u v := by
  cases u with
  | none =>
    cases v with
    | none => exact .refl _
    | some v =>
      cases v with
      | none => exact .rel _ _ (Or.inr ⟨rfl,rfl⟩)
      | some i => cases h
  | some u =>
    cases v with
    | none =>
      cases u with
      | none => exact .symm _ _ (.rel _ _ (Or.inr ⟨rfl,rfl⟩))
      | some i => cases h
    | some v =>
      change u = v at h
      subst v
      exact .refl _
theorem ac:0=0:=rfl
end
mutual
theorem loop_connected_iff [DecidableEq I] [Fintype I]
    (L : β → I) (n : ℕ) (hn : 2 ≤ n) (k : Fin (n - 1))
    (M : Matching (Fin n ⊕ β)) (h : M (rootDart n hn) = partnerDart n hn k) :
    (∀ i, Relation.EqvGen (Link (vertexLabel L) M) none i) ↔
      (∀ i, Relation.EqvGen
        (bridge (Link (vertexLabel (vertexLabel L)) (cutMatching n hn k M h))
          none (some none)) none i) := by
  let N := cutMatching n hn k M h
  let R := Link (vertexLabel L) M
  let T := bridge (Link (vertexLabel (vertexLabel L)) N) none (some none)
  apply root_connected_iff R T Option.join join_surjective none
  · exact join_fiber _
  · intro i j hij u v hu hv
    obtain ⟨z,rfl,rfl⟩ := hij
    by_cases ha : z = rootDart n hn
    · subst z
      rw [h] at hv
      change Option.join u = none at hu
      change Option.join v = none at hv
      exact join_fiber _ u v (hu.trans hv.symm)
    · by_cases hb : z = partnerDart n hn k
      · subst z
        rw [partner_reverse M h] at hv
        change Option.join u = none at hu
        change Option.join v = none at hv
        exact join_fiber _ u v (hu.trans hv.symm)
      · let e := loopEquiv (β := β) n hn k
        let d := e ⟨z,ha,hb⟩
        have hd : (loopInv n hn k d).val = z := congrArg Subtype.val (e.symm_apply_apply ⟨z,ha,hb⟩)
        have hl : Option.join (vertexLabel (vertexLabel L) d) = vertexLabel L z := by
          rw [← label_inv L n hn k d, hd]
        have hr : Option.join (vertexLabel (vertexLabel L) (N d)) = vertexLabel L (M z) := by
          rw [← label_inv L n hn k (N d), cutMatching_inv, hd]
        exact .trans _ _ _ (join_fiber _ u _ (hu.trans hl.symm))
          (.trans _ _ _ (.rel _ _ (Or.inl ⟨d,rfl,rfl⟩))
            (join_fiber _ _ v (hr.trans hv.symm)))
  · intro u v huv
    rcases huv with ⟨d,rfl,rfl⟩ | ⟨rfl,rfl⟩
    · apply Relation.EqvGen.rel
      refine ⟨(loopInv n hn k d).val, label_inv L n hn k d, ?_⟩
      rw [← cutMatching_inv n hn k M h d]
      exact label_inv L n hn k (N d)
    · exact .refl _
theorem ad:0=0:=rfl
end
end
end U4MapLoopConnectivity
namespace U4MapGenusWeight
open Equiv U4MapMatching U4MapContractionRemain U4MapRootCut
variable {α : Type} [DecidableEq α] [Fintype α]
noncomputable section
abbrev LS := HahnSeries ℤ ℚ
def exponent (rot : Perm α) (M : Matching α) (j : ℤ) (z : ℕ) : ℤ :=
  (Nat.card α : ℤ) + 4 - 2 * j - 2 * ((Nat.card (Quot (rot * toPerm M).SameCycle) + z : ℕ) : ℤ)
def weight (rot : Perm α) (M : Matching α) (j : ℤ) (z : ℕ) : LS :=
  HahnSeries.single (exponent rot M j z) 1
mutual
theorem remaining_card (a b : α) (hab : a ≠ b) :
    Nat.card (Remaining a b) + 2 = Nat.card α := by
  classical
  have hcAB : ({a,b} : Finset α).card = 2 := by simp [hab]
  have hc2 : 2 ≤ Fintype.card α := by
    have h := Finset.card_le_card (Finset.subset_univ ({a,b} : Finset α))
    rw [hcAB,Finset.card_univ] at h
    exact h
  have hcP : Fintype.card {x : α // x ∈ ({a,b} : Finset α)} = 2 := by
    simpa only [Fintype.card_coe] using hcAB
  have hcO : Fintype.card {x : α // x ∉ ({a,b} : Finset α)} = Fintype.card α - 2 := by
    rw [Fintype.card_subtype_compl (fun x => x ∈ ({a,b} : Finset α)),hcP]
  have hc : Nat.card (Remaining a b) = Fintype.card α - 2 := by
    rw [Nat.card_congr (outsideEquiv a b), Nat.card_eq_fintype_card,hcO]
  rw [hc, Nat.card_eq_fintype_card]
  omega
theorem aa:0=0:=rfl
end
mutual
theorem cut_exponent (rot : Perm α) (M : Matching α) (a b : α) (hab : a ≠ b)
    (h : M a = b) (j j' : ℤ) (z : ℕ) :
    exponent rot M j z =
      exponent (remainingRotation rot a b) (restrict M h) j' (z + correction rot a b) +
        2 + 2 * j' - 2 * j := by
  have hc := remaining_card a b hab
  have hf := root_cut_faces rot M a b hab h
  dsimp only [exponent]
  push_cast
  omega
theorem ab:0=0:=rfl
end
mutual
theorem cut_weight (rot : Perm α) (M : Matching α) (a b : α) (hab : a ≠ b)
    (h : M a = b) (j j' : ℤ) (z : ℕ) :
    weight rot M j z = HahnSeries.single (2 + 2 * j' - 2 * j) 1 *
      weight (remainingRotation rot a b) (restrict M h) j' (z + correction rot a b) := by
  unfold weight
  rw [HahnSeries.single_mul_single, mul_one]
  have he := cut_exponent rot M a b hab h j j' z
  apply congrArg (fun e : ℤ => (HahnSeries.single e (1 : ℚ) : LS))
  omega
theorem ac:0=0:=rfl
end
mutual
theorem weight_coefficient (rot : Perm α) (M : Matching α) (j z g E : ℕ)
    (hc : Nat.card α = 2 * E) :
    (weight rot M (j : ℤ) z).coeff (4 * (g : ℤ)) =
      if j + (Nat.card (Quot (rot * toPerm M).SameCycle) + z) + 2 * g = E + 2
      then 1 else 0 := by
  have he : exponent rot M (j : ℤ) z = 4 * (g : ℤ) ↔
      j + (Nat.card (Quot (rot * toPerm M).SameCycle) + z) + 2 * g = E + 2 := by
    dsimp only [exponent]
    rw [hc]
    omega
  have he' : 4 * (g : ℤ) = exponent rot M (j : ℤ) z ↔
      j + (Nat.card (Quot (rot * toPerm M).SameCycle) + z) + 2 * g = E + 2 :=
    ⟨fun h => he.mp h.symm, fun h => (he.mpr h).symm⟩
  simp only [weight, HahnSeries.coeff_single, he']
theorem ad:0=0:=rfl
end
end
end U4MapGenusWeight
namespace U4MapConnectedTutte
variable {R S : Type} [CommSemiring R] [CommSemiring S]
noncomputable section
mutual
theorem System.closed {q : R} {C : List ℕ → R} (hC : System q C)
    (A : Subsemiring R) (hq : q ∈ A) : ∀ l, C l ∈ A := by
  classical
  have H : ∀ N l, l.sum = N → C l ∈ A := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro l hsum
      have low : ∀ t : List ℕ, t.sum < N → C t ∈ A := by
        intro t ht
        exact ih t.sum ht t rfl
      cases l with
      | nil => rw [hC.empty]; exact A.zero_mem
      | cons n l =>
        by_cases hn0 : n = 0
        · subst n
          rw [hC.zero]
          split_ifs
          · exact A.one_mem
          · exact A.zero_mem
        · have hn : 0 < n := Nat.pos_of_ne_zero hn0
          rw [hC.step n l hn]
          apply A.add_mem
          · unfold mergeSource
            apply sum_mem
            intro i hi
            by_cases hm : l[i.val] = 0
            · simpa only [hm, Nat.cast_zero, zero_mul] using A.zero_mem
            · have hmpos : 0 < l[i.val] := Nat.pos_of_ne_zero hm
              have hs := (List.getElem_cons_eraseIdx_perm i.isLt).sum_eq
              have ht : ((n + l[i.val] - 2) :: l.eraseIdx i.val).sum < N := by
                simp only [List.sum_cons] at hs hsum ⊢
                omega
              exact A.mul_mem (natCast_mem A _) (low _ ht)
          · unfold loopSource
            apply sum_mem
            intro a ha
            have ha' := Finset.mem_range.mp ha
            have ht : (a :: (n - a - 2) :: l).sum < N := by
              simp only [List.sum_cons] at hsum ⊢
              omega
            apply A.add_mem (A.mul_mem hq (low _ ht))
            unfold splitSource
            apply list_sum_mem
            intro x hx
            obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
            obtain ⟨l1,l2⟩ := p
            have hs := splits_sum hp
            have h1 : (a :: l1).sum < N := by
              simp only [List.sum_cons] at hsum ⊢
              omega
            have h2 : ((n - a - 2) :: l2).sum < N := by
              simp only [List.sum_cons] at hsum ⊢
              omega
            exact A.mul_mem (low _ h1) (low _ h2)
  intro l
  exact H l.sum l rfl
theorem ac:0=0:=rfl
end
mutual
theorem map_mergeSource (f : R →+* S) (C : List ℕ → R) (n : ℕ) (l : List ℕ) :
    f (mergeSource C n l) = mergeSource (fun t => f (C t)) n l := by
  simp only [mergeSource, map_sum, map_mul, map_natCast]
theorem ad:0=0:=rfl
end
mutual
theorem map_splitSource (f : R →+* S) (C : List ℕ → R) (a b : ℕ) (l : List ℕ) :
    f (splitSource C a b l) = splitSource (fun t => f (C t)) a b l := by
  simp only [splitSource, map_list_sum, List.map_map, Function.comp_def, map_mul]
theorem ae:0=0:=rfl
end
mutual
theorem map_loopSource (f : R →+* S) (C : List ℕ → R) (q : R) (n : ℕ) (l : List ℕ) :
    f (loopSource C q n l) = loopSource (fun t => f (C t)) (f q) n l := by
  simp only [loopSource, map_sum, map_add, map_mul, map_splitSource]
theorem af:0=0:=rfl
end
mutual
theorem System.map {q : R} {C : List ℕ → R} (hC : System q C) (f : R →+* S) :
    System (f q) (fun t => f (C t)) where
  empty := by rw [hC.empty, map_zero]
  zero l := by rw [hC.zero]; split_ifs <;> simp
  step n l hn := by
    rw [hC.step n l hn, map_add, map_mergeSource, map_loopSource]
theorem ag:0=0:=rfl
end
end
end U4MapConnectedTutte
namespace U4MapMergeConnectivity
open Equiv U4MapMatching U4MapComponents U4MapMergeCoordinates U4MapRootCut
  U4MapTwoRoots U4MapRelationTransport U4MapLoopConnectivity
variable {β I : Type}
noncomputable section
def cutMatching (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (M : Matching (Fin n ⊕ (Fin m ⊕ β)))
    (h : M (rootDart n m hn) = partnerDart n m hm) :
    Matching (Fin (n + m - 2) ⊕ β) :=
  relabelMatching (mergeEquiv n m hn hm) (restrict M h)
mutual
theorem cutMatching_inv (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (M : Matching (Fin n ⊕ (Fin m ⊕ β)))
    (h : M (rootDart n m hn) = partnerDart n m hm)
    (y : Fin (n + m - 2) ⊕ β) :
    (mergeInv n m hn hm (cutMatching n m hn hm M h y)).val = M (mergeInv n m hn hm y).val := by
  let e := mergeEquiv (β := β) n m hn hm
  change (e.symm (e (restrict M h (e.symm y)))).val = M (e.symm y).val
  rw [e.symm_apply_apply]
  rfl
theorem aa:0=0:=rfl
end
mutual
theorem label_inv (L : β → I) (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (y : Fin (n + m - 2) ⊕ β) :
    Option.join (vertexLabel (vertexLabel L) (mergeInv n m hn hm y).val) = vertexLabel L y := by
  cases y with
  | inl t =>
    by_cases h : t.val < m - 1 <;> simp [mergeInv, h, vertexLabel]
  | inr b => rfl
theorem ab:0=0:=rfl
end
mutual
theorem join_fiber_related (R : Option (Option I) → Option (Option I) → Prop)
    (hrs : Relation.EqvGen R none (some none))
    (u v : Option (Option I)) (h : Option.join u = Option.join v) : Relation.EqvGen R u v := by
  have hbridge := join_fiber R u v h
  apply push_path _ R id ?_ hbridge
  intro a b hab
  rcases hab with hab | ⟨rfl,rfl⟩
  · exact .rel _ _ hab
  · exact hrs
theorem ac:0=0:=rfl
end
mutual
theorem merge_connected_iff [DecidableEq I] [Fintype I]
    (L : β → I) (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (M : Matching (Fin n ⊕ (Fin m ⊕ β)))
    (h : M (rootDart n m hn) = partnerDart n m hm) :
    (∀ i, Relation.EqvGen (Link (vertexLabel (vertexLabel L)) M) none i) ↔
      (∀ i, Relation.EqvGen (Link (vertexLabel L) (cutMatching n m hn hm M h)) none i) := by
  let N := cutMatching n m hn hm M h
  let R := Link (vertexLabel (vertexLabel L)) M
  let T := Link (vertexLabel L) N
  have hrs : Relation.EqvGen R none (some none) := by
    apply Relation.EqvGen.rel
    exact ⟨rootDart n m hn, rfl, by rw [h]; rfl⟩
  apply (root_connected_iff T R Option.join join_surjective none
    (join_fiber_related R hrs) ?_ ?_).symm
  · intro i j hij u v hu hv
    obtain ⟨d,rfl,rfl⟩ := hij
    have hl := label_inv L n m hn hm d
    have hr : Option.join (vertexLabel (vertexLabel L) (M (mergeInv n m hn hm d).val)) =
        vertexLabel L (N d) := by
      rw [← cutMatching_inv n m hn hm M h d]
      exact label_inv L n m hn hm (N d)
    exact .trans _ _ _ (join_fiber_related R hrs u _ (hu.trans hl.symm))
      (.trans _ _ _ (.rel _ _ ⟨(mergeInv n m hn hm d).val,rfl,rfl⟩)
        (join_fiber_related R hrs _ v (hr.trans hv.symm)))
  · intro i j hij
    obtain ⟨z,rfl,rfl⟩ := hij
    by_cases ha : z = rootDart n m hn
    · subst z
      rw [h]
      exact .refl _
    · by_cases hb : z = partnerDart n m hm
      · subst z
        rw [partner_reverse M h]
        exact .refl _
      · let e := mergeEquiv (β := β) n m hn hm
        let d := e ⟨z,ha,hb⟩
        have hd : (mergeInv n m hn hm d).val = z := congrArg Subtype.val (e.symm_apply_apply ⟨z,ha,hb⟩)
        apply Relation.EqvGen.rel
        refine ⟨d, ?_, ?_⟩
        · rw [← label_inv L n m hn hm d, hd]
        · rw [← label_inv L n m hn hm (N d), cutMatching_inv, hd]
theorem ad:0=0:=rfl
end
end
end U4MapMergeConnectivity
namespace U4MapComponents
open U4MapMatching
variable {α I : Type} [DecidableEq I] [Fintype I]
noncomputable section
mutual
theorem map_eqvGen {β γ : Type} {R : β → β → Prop} {T : γ → γ → Prop}
    (f : β → γ) (hf : ∀ a b, R a b → Relation.EqvGen T (f a) (f b))
    {a b : β} (h : Relation.EqvGen R a b) : Relation.EqvGen T (f a) (f b) := by
  induction h with
  | rel a b hab => exact hf a b hab
  | refl a => exact .refl _
  | symm a b hab ih => exact .symm _ _ ih
  | trans a b c hab hbc ih1 ih2 => exact .trans _ _ _ ih1 ih2
theorem al:0=0:=rfl
end
mutual
theorem link_glue_left (label : α → I) (S : Finset I)
    (P : Matching (Side label S)) (Q : Matching (Other label S))
    (a b : I) (h : Link (fun x : Side label S => label x.val) P a b) :
    Link label (glue label S P Q) a b := by
  obtain ⟨x, hx, hPx⟩ := h
  refine ⟨x.val, hx, ?_⟩
  change label (glueFun label S P Q x.val) = b
  rw [glueFun_left label S P Q x.val x.2]
  exact hPx
theorem am:0=0:=rfl
end
mutual
theorem glue_component_eq (label : α → I) (root : I) (S : Finset I)
    (P : Matching (Side label S)) (Q : Matching (Other label S)) (hr : root ∈ S)
    (hp : ∀ i ∈ S, Relation.EqvGen (Link (fun x : Side label S => label x.val) P) root i) :
    component label root (glue label S P Q) = S := by
  ext i
  rw [mem_component]
  constructor
  · intro h
    exact (eqvGen_preserves _ (fun a => a ∈ S)
      (closed_link label S _ (glue_closed label S P Q)) h).mp hr
  · intro hi
    exact map_eqvGen id (fun a b h => .rel _ _ (link_glue_left label S P Q a b h)) (hp i hi)
theorem an:0=0:=rfl
end
abbrev RootInside (label : α → I) (root : I) (S : Finset I) :=
  {P : Matching (Side label S) // root ∈ S ∧
    ∀ i ∈ S, Relation.EqvGen (Link (fun x : Side label S => label x.val) P) root i}
abbrev RootData (label : α → I) (root : I) :=
  Σ S : Finset I, RootInside label root S × Matching (Other label S)
def fromMatching (label : α → I) (root : I) (M : Matching α) : RootData label root :=
  ⟨component label root M,
    ⟨⟨restrictLeft label _ M (component_closed label root M), root_mem_component label root M,
      component_restrict_reach label root M⟩,
      restrictRight label _ M (component_closed label root M)⟩⟩
def toMatching (label : α → I) (root : I) (d : RootData label root) : Matching α :=
  glue label d.1 d.2.1.val d.2.2
abbrev toMatching_fromMatching (label : α → I) (root : I) (M : Matching α) :
    toMatching label root (fromMatching label root M) = M :=
  glue_restrict label _ M (component_closed label root M)
mutual
theorem toMatching_injective (label : α → I) (root : I) :
    Function.Injective (toMatching label root) := by
  rintro ⟨S, ⟨⟨P, hr, hp⟩, Q⟩⟩ ⟨T, ⟨⟨U, hs, hu⟩, V⟩⟩ heq
  change glue label S P Q = glue label T U V at heq
  have hST : S = T := by
    calc
      S = component label root (glue label S P Q) := (glue_component_eq label root S P Q hr hp).symm
      _ = component label root (glue label T U V) := congrArg (component label root) heq
      _ = T := glue_component_eq label root T U V hs hu
  subst T
  have hPU : P = U := by
    apply U4MapMatching.ext
    intro x
    apply Subtype.ext
    have h := congrArg (fun M : Matching α => M x.val) heq
    change glueFun label S P Q x.val = glueFun label S U V x.val at h
    rw [glueFun_left label S P Q x.val x.2, glueFun_left label S U V x.val x.2] at h
    exact h
  have hQV : Q = V := by
    apply U4MapMatching.ext
    intro x
    apply Subtype.ext
    have h := congrArg (fun M : Matching α => M x.val) heq
    change glueFun label S P Q x.val = glueFun label S U V x.val at h
    rw [glueFun_right label S P Q x.val x.2, glueFun_right label S U V x.val x.2] at h
    exact h
  subst U
  subst V
  rfl
theorem ao:0=0:=rfl
end
def decompositionEquiv (label : α → I) (root : I) : RootData label root ≃ Matching α :=
  Equiv.ofBijective (toMatching label root)
    ⟨toMatching_injective label root, fun M => ⟨fromMatching label root M,
      toMatching_fromMatching label root M⟩⟩
end
end U4MapComponents
namespace U4MapComponents
open U4MapMatching U4MapTwoRoots
variable {α I : Type} [DecidableEq I] [Fintype I]
noncomputable section
mutual
theorem link_glue_right (label : α → I) (S : Finset I)
    (P : Matching (Side label S)) (Q : Matching (Other label S))
    (a b : I) (h : Link (fun x : Other label S => label x.val) Q a b) :
    Link label (glue label S P Q) a b := by
  obtain ⟨x,hx,hQx⟩ := h
  refine ⟨x.val,hx,?_⟩
  change label (glueFun label S P Q x.val) = b
  rw [glueFun_right label S P Q x.val x.2]
  exact hQx
theorem ap:0=0:=rfl
end
mutual
theorem restricted_right_link_iff (label : α → I) (S : Finset I) (M : Matching α)
    (hc : Closed label S M) (a b : I) (ha : a ∉ S) :
    Link (fun x : Other label S => label x.val) (restrictRight label S M hc) a b ↔
      Link label M a b := by
  constructor
  · rintro ⟨x,hx,hMx⟩; exact ⟨x.val,hx,hMx⟩
  · rintro ⟨x,hx,hMx⟩; exact ⟨⟨x,hx ▸ ha⟩,hx,hMx⟩
theorem aq:0=0:=rfl
end
abbrev ConnectedMatching (label : α → I) (r : I) :=
  {M : Matching α // ∀ i, Relation.EqvGen (Link label M) r i}
abbrev BridgedMatching (label : α → I) (r s : I) :=
  {M : Matching α // ∀ i, Relation.EqvGen (bridge (Link label M) r s) r i}
abbrev SplitData (label : α → I) (r s : I) :=
  {d : RootData label r // s ∉ d.1 ∧
    ∀ i ∉ d.1, Relation.EqvGen (Link (fun x : Other label d.1 => label x.val) d.2.2) s i}
abbrev data_component (label : α → I) (r : I) (d : RootData label r) :
    component label r (toMatching label r d) = d.1 :=
  glue_component_eq label r d.1 d.2.1.val d.2.2 d.2.1.2.1 d.2.1.2.2
mutual
theorem split_not_connected (label : α → I) (r s : I) (d : SplitData label r s) :
    ¬ (∀ i, Relation.EqvGen (Link label (toMatching label r d.val)) r i) := by
  intro h
  have hs := (mem_component label r (toMatching label r d.val) s).mpr (h s)
  rw [data_component] at hs
  exact d.2.1 hs
theorem ar:0=0:=rfl
end
mutual
theorem split_bridge (label : α → I) (r s : I) (d : SplitData label r s) :
    ∀ i, Relation.EqvGen (bridge (Link label (toMatching label r d.val)) r s) r i := by
  intro i
  by_cases hi : i ∈ d.val.1
  · have hp := d.val.2.1.2.2 i hi
    apply old_to_bridge
    exact map_eqvGen id (fun a b h => .rel _ _ (link_glue_left label d.val.1
      d.val.2.1.val d.val.2.2 a b h)) hp
  · have hq := d.2.2 i hi
    have hb : Relation.EqvGen (bridge (Link label (toMatching label r d.val)) r s) r s :=
      .rel _ _ (Or.inr ⟨rfl,rfl⟩)
    apply Relation.EqvGen.trans _ _ _ hb
    apply old_to_bridge
    exact map_eqvGen id (fun a b h => .rel _ _ (link_glue_right label d.val.1
      d.val.2.1.val d.val.2.2 a b h)) hq
theorem as:0=0:=rfl
end
def bridgeFrom (label : α → I) (r s : I) :
    ConnectedMatching label r ⊕ SplitData label r s → BridgedMatching label r s
  | Sum.inl M => ⟨M.val,fun i => old_to_bridge _ r s (M.2 i)⟩
  | Sum.inr d => ⟨toMatching label r d.val,split_bridge label r s d⟩
mutual
theorem bridgeFrom_injective (label : α → I) (r s : I) :
    Function.Injective (bridgeFrom label r s) := by
  intro x y h
  have hm := congrArg Subtype.val h
  cases x with
  | inl M =>
    cases y with
    | inl N => exact congrArg Sum.inl (Subtype.ext hm)
    | inr d =>
      have hc := M.2
      change M.val = toMatching label r d.val at hm
      rw [hm] at hc
      exact False.elim (split_not_connected label r s d hc)
  | inr d =>
    cases y with
    | inl M =>
      have hc := M.2
      change toMatching label r d.val = M.val at hm
      rw [← hm] at hc
      exact False.elim (split_not_connected label r s d hc)
    | inr e =>
      apply congrArg Sum.inr
      apply Subtype.ext
      exact toMatching_injective label r hm
theorem au:0=0:=rfl
end
mutual
theorem bridgeFrom_surjective (label : α → I) (r s : I) :
    Function.Surjective (bridgeFrom label r s) := by
  classical
  intro M
  by_cases hrs : Relation.EqvGen (Link label M.val) r s
  · have hc : ∀ i, Relation.EqvGen (Link label M.val) r i := by
      intro i
      rcases bridge_cover _ r s i (M.2 i) with hi | hi
      · exact hi
      · exact .trans _ _ _ hrs hi
    exact ⟨Sum.inl ⟨M.val,hc⟩,Subtype.ext rfl⟩
  · let S := component label r M.val
    have hs : s ∉ S := by simpa only [S,mem_component] using hrs
    have hc := component_closed label r M.val
    have ho : ∀ i ∉ S, Relation.EqvGen
        (Link (fun x : Other label S => label x.val) (restrictRight label S M.val hc)) s i := by
      intro i hi
      have horig : Relation.EqvGen (Link label M.val) s i := by
        have hnot : ¬ Relation.EqvGen (Link label M.val) r i := by
          simpa only [S,mem_component] using hi
        exact (bridge_cover _ r s i (M.2 i)).resolve_left hnot
      apply lift_eqvGen (Link label M.val) _ (fun a => a ∉ S)
        (fun a b hab => not_congr (closed_link label S M.val hc a b hab)) ?_ horig hs
      intro a b ha hab
      exact .rel _ _ ((restricted_right_link_iff label S M.val hc a b ha).mpr hab)
    let d : SplitData label r s := ⟨fromMatching label r M.val,hs,ho⟩
    refine ⟨Sum.inr d,?_⟩
    apply Subtype.ext
    exact toMatching_fromMatching label r M.val
theorem av:0=0:=rfl
end
def bridgeDecompositionEquiv (label : α → I) (r s : I) :
    ConnectedMatching label r ⊕ SplitData label r s ≃ BridgedMatching label r s :=
  Equiv.ofBijective (bridgeFrom label r s)
    ⟨bridgeFrom_injective label r s,bridgeFrom_surjective label r s⟩
end
end U4MapComponents
namespace U4MapComponentWeights
open Equiv U4MapMatching U4MapComponents U4MapGenusWeight U4MapClosedCycles
variable {α I : Type} [DecidableEq α] [Fintype α] [DecidableEq I] [Fintype I]
noncomputable section
def insideRotation (L : α → I) (S : Finset I) (rot : Perm α)
    (hr : ∀ x, L (rot x) = L x) : Perm (Side L S) :=
  rot.subtypePerm (fun x => by rw [hr x])
def outsideRotation (L : α → I) (S : Finset I) (rot : Perm α)
    (hr : ∀ x, L (rot x) = L x) : Perm (Other L S) :=
  rot.subtypePerm (fun x => by rw [hr x])
mutual
theorem face_cycles_glue (L : α → I) (S : Finset I) (rot : Perm α)
    (hr : ∀ x, L (rot x) = L x)
    (P : Matching (Side L S)) (Q : Matching (Other L S)) :
    Nat.card (Quot (rot * toPerm (glue L S P Q)).SameCycle) =
      Nat.card (Quot (insideRotation L S rot hr * toPerm P).SameCycle) +
        Nat.card (Quot (outsideRotation L S rot hr * toPerm Q).SameCycle) := by
  have hf : ∀ x, L ((rot * toPerm (glue L S P Q)) x) ∈ S ↔ L x ∈ S := by
    intro x
    change L (rot (glue L S P Q x)) ∈ S ↔ _
    rw [hr]
    exact glue_closed L S P Q x
  have hleft : insidePerm (rot * toPerm (glue L S P Q)) (fun x => L x ∈ S) hf =
      insideRotation L S rot hr * toPerm P := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    change rot (glueFun L S P Q x.val) = rot (P x).val
    rw [glueFun_left L S P Q x.val x.2]
  have hright : outsidePerm (rot * toPerm (glue L S P Q)) (fun x => L x ∈ S) hf =
      outsideRotation L S rot hr * toPerm Q := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    change rot (glueFun L S P Q x.val) = rot (Q x).val
    rw [glueFun_right L S P Q x.val x.2]
  have hc := cycles_add (rot * toPerm (glue L S P Q)) (fun x => L x ∈ S) hf
  rw [hleft,hright] at hc
  exact hc
theorem aa:0=0:=rfl
end
mutual
theorem card_partition (L : α → I) (S : Finset I) :
    Nat.card α = Nat.card (Side L S) + Nat.card (Other L S) := by
  have hc := Nat.card_congr (Equiv.sumCompl (fun x => L x ∈ S))
  rw [Nat.card_sum] at hc
  exact hc.symm
theorem ab:0=0:=rfl
end
mutual
theorem weight_glue (L : α → I) (S : Finset I) (rot : Perm α)
    (hr : ∀ x, L (rot x) = L x)
    (P : Matching (Side L S)) (Q : Matching (Other L S)) (j1 j2 : ℤ) (z1 z2 : ℕ) :
    HahnSeries.single 4 (1 : ℚ) * weight rot (glue L S P Q) (j1 + j2) (z1 + z2) =
      weight (insideRotation L S rot hr) P j1 z1 *
        weight (outsideRotation L S rot hr) Q j2 z2 := by
  have hc := card_partition L S
  have hf := face_cycles_glue L S rot hr P Q
  have he : 4 + exponent rot (glue L S P Q) (j1 + j2) (z1 + z2) =
      exponent (insideRotation L S rot hr) P j1 z1 +
        exponent (outsideRotation L S rot hr) Q j2 z2 := by
    dsimp only [exponent]
    push_cast
    omega
  unfold weight
  rw [HahnSeries.single_mul_single,HahnSeries.single_mul_single,he]
theorem ac:0=0:=rfl
end
end
end U4MapComponentWeights
namespace U4MapGenusWeight
open Equiv U4MapMatching U4MapRootCut
variable {α β : Type} [DecidableEq α] [Fintype α] [DecidableEq β] [Fintype β]
noncomputable section
mutual
theorem weight_relabel (e : α ≃ β) (rot : Perm α) (rot' : Perm β)
    (hr : ∀ x, e (rot x) = rot' (e x)) (M : Matching α) (j : ℤ) (z : ℕ) :
    weight rot M j z = weight rot' (relabelMatching e M) j z := by
  have hc := Nat.card_congr e
  have hf : Nat.card (Quot (rot * toPerm M).SameCycle) =
      Nat.card (Quot (rot' * toPerm (relabelMatching e M)).SameCycle) := by
    apply U4MapRelabel.numCycles_eq e
    intro x
    change e (rot (M x)) = rot' (e (M (e.symm (e x))))
    rw [e.symm_apply_apply]
    exact hr (M x)
  simp only [weight,exponent,hc,hf]
theorem ae:0=0:=rfl
end
end
end U4MapGenusWeight
namespace U4MapLoopConnectivity
open Equiv U4MapMatching U4MapLoopCoordinates U4MapRootCut U4MapGenusWeight
  U4MapContractionRemain
variable {β : Type} [DecidableEq β] [Fintype β]
noncomputable section
mutual
theorem loop_weight (n : ℕ) (hn : 2 ≤ n) (k : Fin (n - 1)) (R : Perm β)
    (M : Matching (Fin n ⊕ β)) (h : M (rootDart n hn) = partnerDart n hn k)
    (j : ℤ) (z : ℕ) :
    weight (parentRotation n R) M j z = HahnSeries.single 4 (1 : ℚ) *
      weight (childRotation n k R) (cutMatching n hn k M h) (j + 1)
        (z + ((if k.val = 0 then 1 else 0) + (if n - k.val - 2 = 0 then 1 else 0))) := by
  have hw := cut_weight (parentRotation n R) M (rootDart n hn) (partnerDart n hn k)
    (root_ne_partner n hn k) h j (j + 1) z
  have he : 2 + 2 * (j + 1) - 2 * j = 4 := by ring
  rw [he,correction_loop] at hw
  rw [weight_relabel (loopEquiv n hn k) _ _ (loop_rotation n hn k R)] at hw
  exact hw
theorem ae:0=0:=rfl
end
end
end U4MapLoopConnectivity
namespace U4MapCanonicalBoundary
open Equiv U4MapMatching U4MapComponents U4MapComponentWeights U4MapLoopConnectivity
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
abbrev Darts (n : I → ℕ) := Σ i, Fin (n i)
def rotation (n : I → ℕ) : Perm (Darts n) := Equiv.sigmaCongrRight (fun i => finRotate (n i))
def zeros (n : I → ℕ) : ℕ := ∑ i, if n i = 0 then 1 else 0
def consDegree (n0 : ℕ) (n : I → ℕ) : Option I → ℕ
  | none => n0
  | some i => n i
def headEquiv (n0 : ℕ) (n : I → ℕ) : Darts (consDegree n0 n) ≃ Fin n0 ⊕ Darts n where
  toFun x := match x with
    | ⟨none,k⟩ => Sum.inl k
    | ⟨some i,k⟩ => Sum.inr ⟨i,k⟩
  invFun x := match x with
    | Sum.inl k => ⟨none,k⟩
    | Sum.inr ⟨i,k⟩ => ⟨some i,k⟩
  left_inv x := by rcases x with ⟨i,k⟩; cases i <;> rfl
  right_inv x := by cases x <;> rfl
mutual
theorem head_rotation (n0 : ℕ) (n : I → ℕ) (x : Darts (consDegree n0 n)) :
    headEquiv n0 n (rotation (consDegree n0 n) x) =
      U4MapLoopCoordinates.parentRotation n0 (rotation n) (headEquiv n0 n x) := by
  rcases x with ⟨i,k⟩
  cases i <;> rfl
theorem aa:0=0:=rfl
end
mutual
theorem head_label (n0 : ℕ) (n : I → ℕ) (x : Darts (consDegree n0 n)) :
    vertexLabel Sigma.fst (headEquiv n0 n x) = x.1 := by
  rcases x with ⟨i,k⟩
  cases i <;> rfl
theorem ab:0=0:=rfl
end
def reindex (e : I ≃ J) (n : J → ℕ) : Darts (fun i => n (e i)) ≃ Darts n :=
  Equiv.sigmaCongr e (fun i => Equiv.refl _)
mutual
theorem reindex_rotation (e : I ≃ J) (n : J → ℕ) (x : Darts (fun i => n (e i))) :
    reindex e n (rotation (fun i => n (e i)) x) = rotation n (reindex e n x) := by
  rcases x with ⟨i,k⟩
  rfl
theorem ac:0=0:=rfl
end
def insideEquiv (n : I → ℕ) (S : Finset I) :
    Side (Sigma.fst : Darts n → I) S ≃ Darts (fun i : S => n i.val) where
  toFun x := ⟨⟨x.val.1,x.2⟩,x.val.2⟩
  invFun x := ⟨⟨x.1.val,x.2⟩,x.1.2⟩
  left_inv x := rfl
  right_inv x := rfl
def outsideEquiv (n : I → ℕ) (S : Finset I) :
    Other (Sigma.fst : Darts n → I) S ≃ Darts (fun i : {i : I // i ∉ S} => n i.val) where
  toFun x := ⟨⟨x.val.1,x.2⟩,x.val.2⟩
  invFun x := ⟨⟨x.1.val,x.2⟩,x.1.2⟩
  left_inv x := rfl
  right_inv x := rfl
abbrev inside_rotation (n : I → ℕ) (S : Finset I)
    (x : Side (Sigma.fst : Darts n → I) S) :
    insideEquiv n S (insideRotation Sigma.fst S (rotation n) (fun _ => rfl) x) =
      rotation (fun i : S => n i.val) (insideEquiv n S x) := rfl
abbrev outside_rotation (n : I → ℕ) (S : Finset I)
    (x : Other (Sigma.fst : Darts n → I) S) :
    outsideEquiv n S (outsideRotation Sigma.fst S (rotation n) (fun _ => rfl) x) =
      rotation (fun i : {i : I // i ∉ S} => n i.val) (outsideEquiv n S x) := rfl
mutual
theorem card_darts (n : I → ℕ) : Nat.card (Darts n) = ∑ i, n i := by
  simp only [Nat.card_eq_fintype_card,Fintype.card_sigma,Fintype.card_fin]
theorem ad:0=0:=rfl
end
mutual
theorem zeros_cons (n0 : ℕ) (n : I → ℕ) :
    zeros (consDegree n0 n) = (if n0 = 0 then 1 else 0) + zeros n := by
  simp only [zeros,Fintype.sum_option,consDegree,Option.elim_none,Option.elim_some]
  rfl
theorem ae:0=0:=rfl
end
mutual
theorem zeros_partition (n : I → ℕ) (S : Finset I) :
    zeros (fun i : S => n i.val) + zeros (fun i : {i : I // i ∉ S} => n i.val) = zeros n := by
  have he := (Equiv.sumCompl (fun i : I => i ∈ S)).sum_comp (fun i => if n i = 0 then 1 else 0)
  rw [Fintype.sum_sum_type] at he
  exact he
theorem af:0=0:=rfl
end
end
end U4MapCanonicalBoundary
namespace U4MapComponents
open U4MapMatching
variable {α I R : Type} [Finite α] [DecidableEq I] [Fintype I] [CommSemiring R]
noncomputable section
abbrev ConnectedOn (label : α → I) (S : Finset I) (r : I) :=
  {P : Matching (Side label S) // ∀ i ∈ S,
    Relation.EqvGen (Link (fun x : Side label S => label x.val) P) r i}
abbrev ConnectedOff (label : α → I) (S : Finset I) (s : I) :=
  {Q : Matching (Other label S) // ∀ i ∉ S,
    Relation.EqvGen (Link (fun x : Other label S => label x.val) Q) s i}
abbrev ProperSides (r s : I) := {S : Finset I // r ∈ S ∧ s ∉ S}
noncomputable instance fintypeSplitData (label : α → I) (r s : I) :
    Fintype (SplitData label r s) := Fintype.ofFinite _
def splitDataEquiv (label : α → I) (r s : I) :
    SplitData label r s ≃
      Σ S : ProperSides r s, ConnectedOn label S.val r × ConnectedOff label S.val s where
  toFun d := ⟨⟨d.val.1,d.val.2.1.2.1,d.2.1⟩,
    ⟨⟨d.val.2.1.val,d.val.2.1.2.2⟩,⟨d.val.2.2,d.2.2⟩⟩⟩
  invFun d := ⟨⟨d.1.val,⟨⟨d.2.1.val,d.1.2.1,d.2.1.2⟩,d.2.2.val⟩⟩,d.1.2.2,d.2.2.2⟩
  left_inv d := by
    rcases d with ⟨⟨S,⟨⟨P,hr,hp⟩,Q⟩⟩,hs,hq⟩
    rfl
  right_inv d := by
    rcases d with ⟨⟨S,hr,hs⟩,⟨⟨P,hp⟩,⟨Q,hq⟩⟩⟩
    rfl
def connectedSum (label : α → I) (r : I) (w : Matching α → R) : R := by
  classical
  letI : Fintype (ConnectedMatching label r) := Fintype.ofFinite _
  exact ∑ M : ConnectedMatching label r, w M.val
def bridgedSum (label : α → I) (r s : I) (w : Matching α → R) : R := by
  classical
  letI : Fintype (BridgedMatching label r s) := Fintype.ofFinite _
  exact ∑ M : BridgedMatching label r s, w M.val
def insideSum (label : α → I) (S : Finset I) (r : I)
    (w : Matching (Side label S) → R) : R := by
  classical
  letI : Fintype (ConnectedOn label S r) := Fintype.ofFinite _
  exact ∑ P : ConnectedOn label S r, w P.val
def outsideSum (label : α → I) (S : Finset I) (s : I)
    (w : Matching (Other label S) → R) : R := by
  classical
  letI : Fintype (ConnectedOff label S s) := Fintype.ofFinite _
  exact ∑ Q : ConnectedOff label S s, w Q.val
mutual
theorem connectedSum_factor (label : α → I) (r : I) (c : R) (w : Matching α → R) :
    connectedSum label r (fun M => c * w M) = c * connectedSum label r w := by
  classical
  unfold connectedSum
  rw [Finset.mul_sum]
theorem ax:0=0:=rfl
end
mutual
theorem bridgedSum_decomposition (label : α → I) (r s : I) (w : Matching α → R) :
    bridgedSum label r s w = connectedSum label r w +
      ∑ d : SplitData label r s, w (toMatching label r d.val) := by
  classical
  letI : Fintype (ConnectedMatching label r) := Fintype.ofFinite _
  letI : Fintype (SplitData label r s) := Fintype.ofFinite _
  letI : Fintype (BridgedMatching label r s) := Fintype.ofFinite _
  unfold bridgedSum connectedSum
  have he := (bridgeDecompositionEquiv label r s).sum_comp (fun M => w M.val)
  rw [← he,Fintype.sum_sum_type]
  rfl
theorem ay:0=0:=rfl
end
mutual
theorem splitData_sum_factor (label : α → I) (r s : I)
    (wl : ∀ S : Finset I, Matching (Side label S) → R)
    (wr : ∀ S : Finset I, Matching (Other label S) → R) :
    (∑ d : SplitData label r s, wl d.val.1 d.val.2.1.val * wr d.val.1 d.val.2.2) =
      ∑ S : ProperSides r s,
        insideSum label S.val r (wl S.val) * outsideSum label S.val s (wr S.val) := by
  classical
  letI : Fintype (SplitData label r s) := Fintype.ofFinite _
  letI : ∀ S : ProperSides r s, Fintype (ConnectedOn label S.val r) := fun _ => Fintype.ofFinite _
  letI : ∀ S : ProperSides r s, Fintype (ConnectedOff label S.val s) := fun _ => Fintype.ofFinite _
  have he := (splitDataEquiv label r s).symm.sum_comp
    (fun d => wl d.val.1 d.val.2.1.val * wr d.val.1 d.val.2.2)
  rw [← he,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Fintype.sum_prod_type]
  unfold insideSum outsideSum
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro P hP
  rw [Finset.mul_sum]
  rfl
theorem ba:0=0:=rfl
end
mutual
theorem bridgedSum_factor (label : α → I) (r s : I) (w : Matching α → R)
    (wl : ∀ S : Finset I, Matching (Side label S) → R)
    (wr : ∀ S : Finset I, Matching (Other label S) → R)
    (hw : ∀ S P Q, w (glue label S P Q) = wl S P * wr S Q) :
    bridgedSum label r s w = connectedSum label r w +
      ∑ S : ProperSides r s,
        insideSum label S.val r (wl S.val) * outsideSum label S.val s (wr S.val) := by
  classical
  rw [bridgedSum_decomposition]
  congr 1
  calc
    _ = ∑ d : SplitData label r s, wl d.val.1 d.val.2.1.val * wr d.val.1 d.val.2.2 := by
      apply Finset.sum_congr rfl
      intro d hd
      exact hw d.val.1 d.val.2.1.val d.val.2.2
    _ = _ := splitData_sum_factor label r s wl wr
theorem bb:0=0:=rfl
end
end
end U4MapComponents
namespace U4MapConnectedRelabel
open Equiv U4MapMatching U4MapComponents U4MapRootCut U4MapRelationTransport
variable {α β I J : Type}
noncomputable section
def Connected (L : α → I) (M : Matching α) : Prop :=
  ∀ i j, Relation.EqvGen (Link L M) i j
noncomputable instance finitelyConnected [Finite α] (L : α → I) :
    Fintype {M : Matching α // Connected L M} := Fintype.ofFinite _
noncomputable instance finitelyRootConnected [Finite α] [DecidableEq I] [Fintype I]
    (L : α → I) (r : I) : Fintype (ConnectedMatching L r) := Fintype.ofFinite _
mutual
theorem connected_iff_root (L : α → I) (M : Matching α) (r : I) :
    Connected L M ↔ ∀ i, Relation.EqvGen (Link L M) r i := by
  constructor
  · intro h i; exact h r i
  · intro h i j; exact .trans _ _ _ (.symm _ _ (h i)) (h j)
theorem aa:0=0:=rfl
end
mutual
theorem relabel_apply (e : α ≃ β) (M : Matching α) (x : α) :
    relabelMatching e M (e x) = e (M x) := by simp only [relabelMatching,Equiv.symm_apply_apply]
theorem ab:0=0:=rfl
end
mutual
theorem link_iff (e : α ≃ β) (v : I ≃ J) (L : α → I) (L' : β → J)
    (hl : ∀ x, L' (e x) = v (L x)) (M : Matching α) (i j : I) :
    Link L M i j ↔ Link L' (relabelMatching e M) (v i) (v j) := by
  constructor
  · rintro ⟨x,hx,hy⟩
    refine ⟨e x,?_,?_⟩
    · rw [hl,hx]
    · rw [relabel_apply,hl,hy]
  · rintro ⟨y,hy,hMy⟩
    refine ⟨e.symm y,?_,?_⟩
    · apply v.injective
      rw [← hl,Equiv.apply_symm_apply,hy]
    · apply v.injective
      rw [← hl]
      exact hMy
theorem ac:0=0:=rfl
end
mutual
theorem path_iff (e : α ≃ β) (v : I ≃ J) (L : α → I) (L' : β → J)
    (hl : ∀ x, L' (e x) = v (L x)) (M : Matching α) (i j : I) :
    Relation.EqvGen (Link L M) i j ↔
      Relation.EqvGen (Link L' (relabelMatching e M)) (v i) (v j) := by
  constructor
  · intro h
    exact push_path _ _ v (fun a b hab => .rel _ _ ((link_iff e v L L' hl M a b).mp hab)) h
  · intro h
    have hf : ∀ a b, Link L' (relabelMatching e M) a b →
        Relation.EqvGen (Link L M) (v.symm a) (v.symm b) := by
      intro a b hab
      apply Relation.EqvGen.rel
      apply (link_iff e v L L' hl M (v.symm a) (v.symm b)).mpr
      simpa only [Equiv.apply_symm_apply] using hab
    simpa only [Equiv.symm_apply_apply] using push_path _ _ v.symm hf h
theorem ad:0=0:=rfl
end
mutual
theorem connected_iff (e : α ≃ β) (v : I ≃ J) (L : α → I) (L' : β → J)
    (hl : ∀ x, L' (e x) = v (L x)) (M : Matching α) :
    Connected L M ↔ Connected L' (relabelMatching e M) := by
  constructor
  · intro h a b
    obtain ⟨i,rfl⟩ := v.surjective a
    obtain ⟨j,rfl⟩ := v.surjective b
    exact (path_iff e v L L' hl M i j).mp (h i j)
  · intro h i j
    exact (path_iff e v L L' hl M i j).mpr (h (v i) (v j))
theorem ae:0=0:=rfl
end
def matchingEquiv (e : α ≃ β) (v : I ≃ J) (L : α → I) (L' : β → J)
    (hl : ∀ x, L' (e x) = v (L x)) :
    {M : Matching α // Connected L M} ≃ {M : Matching β // Connected L' M} :=
  Equiv.subtypeEquiv (matchingRelabelEquiv e) (connected_iff e v L L' hl)
end
end U4MapConnectedRelabel
namespace U4MapCanonicalBoundary
open Equiv U4MapMatching U4MapConnectedRelabel U4MapRootCut U4MapGenusWeight
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
def count (n : I → ℕ) : LS := by
  classical
  letI : Fintype {M : Matching (Darts n) // Connected Sigma.fst M} := Fintype.ofFinite _
  exact if Fintype.card I = 0 then 0 else
    ∑ M : {M : Matching (Darts n) // Connected Sigma.fst M},
      weight (rotation n) M.val (Fintype.card I : ℤ) (zeros n)
abbrev zeros_reindex (e : I ≃ J) (n : J → ℕ) :
    zeros (fun i => n (e i)) = zeros n := e.sum_comp (fun i => if n i = 0 then 1 else 0)
mutual
theorem count_reindex (e : I ≃ J) (n : J → ℕ) : count (fun i => n (e i)) = count n := by
  classical
  have hc := Fintype.card_congr e
  have hz := zeros_reindex e n
  unfold count
  rw [hc]
  split_ifs
  · rfl
  · apply Fintype.sum_equiv (U4MapConnectedRelabel.matchingEquiv (reindex e n) e
      Sigma.fst Sigma.fst (fun _ => rfl))
    intro M
    rw [weight_relabel (reindex e n) _ _ (reindex_rotation e n)]
    rw [hz]
    rfl
theorem ag:0=0:=rfl
end
def headCount (n0 : ℕ) (n : I → ℕ) : LS :=
  U4MapComponents.connectedSum (U4MapLoopConnectivity.vertexLabel Sigma.fst) none
    (fun M => weight (U4MapLoopCoordinates.parentRotation n0 (rotation n)) M
      ((Fintype.card I + 1 : ℕ) : ℤ) ((if n0 = 0 then 1 else 0) + zeros n))
mutual
theorem count_cons (n0 : ℕ) (n : I → ℕ) : count (consDegree n0 n) = headCount n0 n := by
  classical
  let E := U4MapConnectedRelabel.matchingEquiv (headEquiv n0 n) (Equiv.refl (Option I))
    Sigma.fst (U4MapLoopConnectivity.vertexLabel Sigma.fst) (head_label n0 n)
  let F : {M : Matching (Fin n0 ⊕ Darts n) //
      Connected (U4MapLoopConnectivity.vertexLabel Sigma.fst) M} ≃
      U4MapComponents.ConnectedMatching (U4MapLoopConnectivity.vertexLabel Sigma.fst) none :=
    Equiv.subtypeEquivRight (fun M => connected_iff_root _ M none)
  unfold count headCount U4MapComponents.connectedSum
  simp only [Fintype.card_option,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,ite_false]
  apply Fintype.sum_equiv (E.trans F)
  intro M
  rw [weight_relabel (headEquiv n0 n) _ _ (head_rotation n0 n),zeros_cons]
  rfl
theorem ah:0=0:=rfl
end
end
end U4MapCanonicalBoundary
namespace U4MapCanonicalBoundary
open Equiv U4MapMatching U4MapComponents U4MapLoopConnectivity U4MapGenusWeight
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
def emptyMatching {α : Type} [IsEmpty α] : Matching α where
  toFun x := isEmptyElim x
  involutive x := isEmptyElim x
  noFixed x := isEmptyElim x
instance matchingEmptySubsingleton {α : Type} [IsEmpty α] : Subsingleton (Matching α) :=
  ⟨fun M N => U4MapMatching.ext (fun x => isEmptyElim x)⟩
mutual
theorem zero_root_reachable {β : Type} (L : β → I) (M : Matching (Fin 0 ⊕ β))
    (i : Option I) (h : Relation.EqvGen (Link (vertexLabel L) M) none i) : i = none := by
  have he : ∀ a b, Link (vertexLabel L) M a b → (a = none ↔ b = none) := by
    rintro a b ⟨x,rfl,rfl⟩
    cases x with
    | inl t => exact Fin.elim0 t
    | inr y =>
      cases hm : M (Sum.inr y) with
      | inl t => exact Fin.elim0 t
      | inr z => simp [vertexLabel,hm]
  exact (eqvGen_preserves _ (fun a => a = none) he h).mp rfl
theorem ai:0=0:=rfl
end
mutual
theorem headCount_zero (n : I → ℕ) : headCount 0 n = if Fintype.card I = 0 then 1 else 0 := by
  classical
  by_cases hc : Fintype.card I = 0
  · letI : IsEmpty I := Fintype.card_eq_zero_iff.mp hc
    have hconn : ∀ i : Option I, Relation.EqvGen
        (Link (vertexLabel Sigma.fst) (emptyMatching : Matching (Fin 0 ⊕ Darts n))) none i := by
      intro i
      cases i with
      | none => exact .refl _
      | some i => exact isEmptyElim i
    letI : Unique (ConnectedMatching (vertexLabel Sigma.fst : Fin 0 ⊕ Darts n → Option I) none) :=
      ⟨⟨⟨emptyMatching,hconn⟩⟩,fun _ => Subsingleton.elim _ _⟩
    unfold headCount connectedSum
    rw [if_pos hc,Fintype.sum_unique]
    simp [weight,exponent,zeros]
  · have hpos : 0 < Fintype.card I := Nat.pos_of_ne_zero hc
    letI : Nonempty I := Fintype.card_pos_iff.mp hpos
    let i : I := Classical.choice inferInstance
    letI : IsEmpty (ConnectedMatching (vertexLabel Sigma.fst : Fin 0 ⊕ Darts n → Option I) none) :=
      ⟨fun M => by
        have hh := zero_root_reachable Sigma.fst M.val (some i) (M.2 (some i))
        cases hh⟩
    unfold headCount connectedSum
    rw [if_neg hc]
    exact Fintype.sum_empty _
theorem aj:0=0:=rfl
end
end
end U4MapCanonicalBoundary
namespace U4MapFiberSum
open Equiv U4MapMatching U4MapRootCut U4MapConnectedRelabel
variable {α β R : Type} [Finite α] [Finite β] [AddCommMonoid R]
noncomputable section
noncomputable instance fintypeFiber (a b : α) : Fintype {M : Matching α // M a = b} :=
  Fintype.ofFinite _
def allSum (w : Matching α → R) : R := by
  classical
  letI : Fintype (Matching α) := Fintype.ofFinite _
  exact ∑ M : Matching α, w M
def fiberSum (a b : α) (w : Matching α → R) : R := by
  classical
  letI : Fintype {M : Matching α // M a = b} := Fintype.ofFinite _
  exact ∑ M : {M : Matching α // M a = b}, w M.val
mutual
theorem allSum_fiber [Fintype α] (a : α) (w : Matching α → R) :
    allSum w = ∑ b : α, fiberSum a b w := by
  classical
  letI : Fintype (Matching α) := Fintype.ofFinite _
  letI : ∀ b : α, Fintype {M : Matching α // M a = b} := fun _ => Fintype.ofFinite _
  unfold allSum fiberSum
  have he := (Equiv.sigmaFiberEquiv (fun M : Matching α => M a)).sum_comp w
  rw [← he,Fintype.sum_sigma]
  rfl
theorem aa:0=0:=rfl
end
mutual
theorem fiberSum_self (a : α) (w : Matching α → R) : fiberSum a a w = 0 := by
  classical
  letI : IsEmpty {M : Matching α // M a = a} := ⟨fun M => M.val.noFixed a M.2⟩
  unfold fiberSum
  exact Fintype.sum_empty _
theorem ab:0=0:=rfl
end
def relabelFiberEquiv (e : α ≃ β) (a b : α) :
    {M : Matching α // M a = b} ≃ {N : Matching β // N (e a) = e b} :=
  Equiv.subtypeEquiv (matchingRelabelEquiv e) (fun M => by
    change M a = b ↔ relabelMatching e M (e a) = e b
    rw [relabel_apply]
    exact e.injective.eq_iff.symm)
mutual
theorem fiberSum_relabel (e : α ≃ β) (a b : α) (w : Matching α → R) (w' : Matching β → R)
    (hw : ∀ M, w M = w' (relabelMatching e M)) :
    fiberSum a b w = fiberSum (e a) (e b) w' := by
  classical
  unfold fiberSum
  apply Fintype.sum_equiv (relabelFiberEquiv e a b)
  intro M
  exact hw M.val
theorem ac:0=0:=rfl
end
mutual
theorem allSum_subtype (P : Matching α → Prop) (w : Matching α → R) [DecidablePred P] :
    allSum (fun M => if P M then w M else 0) =
      by
        classical
        letI : Fintype {M : Matching α // P M} := Fintype.ofFinite _
        exact ∑ M : {M : Matching α // P M}, w M.val := by
  classical
  letI : Fintype (Matching α) := Fintype.ofFinite _
  letI : Fintype {M : Matching α // P M} := Fintype.ofFinite _
  unfold allSum
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) w
theorem ad:0=0:=rfl
end
end
end U4MapFiberSum
namespace U4MapSubsetConnected
open U4MapComponents U4MapMatching
variable {I α : Type}
mutual
theorem lift_subtype_path (R : I → I → Prop) (P : I → Prop)
    (T : {i : I // P i} → {i : I // P i} → Prop)
    (hpres : ∀ a b, R a b → (P a ↔ P b))
    (hedge : ∀ a b (ha : P a) (hb : P b), R a b → T ⟨a,ha⟩ ⟨b,hb⟩)
    {a b : I} (h : Relation.EqvGen R a b) :
    ∀ ha hb, Relation.EqvGen T ⟨a,ha⟩ ⟨b,hb⟩ := by
  induction h with
  | rel a b h => intro ha hb; exact .rel _ _ (hedge a b ha hb h)
  | refl a => intro ha hb; exact .refl _
  | symm a b h ih => intro ha hb; exact .symm _ _ (ih hb ha)
  | trans a b c h1 h2 ih1 ih2 =>
    intro ha hc
    have hb := (eqvGen_preserves R P hpres h1).mp ha
    exact .trans _ _ _ (ih1 ha hb) (ih2 hb hc)
theorem aa:0=0:=rfl
end
noncomputable section
variable [DecidableEq I] [Fintype I]
def subtypeLabel (L : α → I) (S : Finset I) : Side L S → S := fun x => ⟨L x.val,x.2⟩
mutual
theorem root_on_iff (L : α → I) (S : Finset I) (r : I) (hr : r ∈ S)
    (M : Matching (Side L S)) :
    (∀ i ∈ S, Relation.EqvGen (Link (fun x : Side L S => L x.val) M) r i) ↔
      (∀ i : S, Relation.EqvGen (Link (subtypeLabel L S) M) (⟨r,hr⟩ : S) i) := by
  let R := Link (fun x : Side L S => L x.val) M
  let T := Link (subtypeLabel L S) M
  have hp : ∀ a b, R a b → (a ∈ S ↔ b ∈ S) := by
    rintro a b ⟨x,rfl,rfl⟩
    exact iff_of_true x.2 (M x).2
  have he : ∀ a b (ha : a ∈ S) (hb : b ∈ S), R a b → T ⟨a,ha⟩ ⟨b,hb⟩ := by
    rintro a b ha hb ⟨x,hx,hy⟩
    exact ⟨x,Subtype.ext hx,Subtype.ext hy⟩
  constructor
  · intro h i
    exact lift_subtype_path R (fun a => a ∈ S) T hp he (h i.val i.2) hr i.2
  · intro h i hi
    apply U4MapRelationTransport.push_path T R Subtype.val ?_ (h ⟨i,hi⟩)
    rintro a b ⟨x,hx,hy⟩
    exact .rel _ _ ⟨x,congrArg Subtype.val hx,congrArg Subtype.val hy⟩
theorem ab:0=0:=rfl
end
def offLabel (L : α → I) (S : Finset I) : Other L S → {i : I // i ∉ S} :=
  fun x => ⟨L x.val,x.2⟩
mutual
theorem root_off_iff (L : α → I) (S : Finset I) (r : I) (hr : r ∉ S)
    (M : Matching (Other L S)) :
    (∀ i ∉ S, Relation.EqvGen (Link (fun x : Other L S => L x.val) M) r i) ↔
      (∀ i : {i : I // i ∉ S}, Relation.EqvGen (Link (offLabel L S) M) (⟨r,hr⟩) i) := by
  let R := Link (fun x : Other L S => L x.val) M
  let T := Link (offLabel L S) M
  have hp : ∀ a b, R a b → (a ∉ S ↔ b ∉ S) := by
    rintro a b ⟨x,rfl,rfl⟩
    exact iff_of_true x.2 (M x).2
  have he : ∀ a b (ha : a ∉ S) (hb : b ∉ S), R a b → T ⟨a,ha⟩ ⟨b,hb⟩ := by
    rintro a b ha hb ⟨x,hx,hy⟩
    exact ⟨x,Subtype.ext hx,Subtype.ext hy⟩
  constructor
  · intro h i
    exact lift_subtype_path R (fun a => a ∉ S) T hp he (h i.val i.2) hr i.2
  · intro h i hi
    apply U4MapRelationTransport.push_path T R Subtype.val ?_ (h ⟨i,hi⟩)
    rintro a b ⟨x,hx,hy⟩
    exact .rel _ _ ⟨x,congrArg Subtype.val hx,congrArg Subtype.val hy⟩
theorem ac:0=0:=rfl
end
end
end U4MapSubsetConnected
namespace U4MapConnectedRelabel
open Equiv U4MapComponents U4MapMatching U4MapRootCut
variable {α β I J : Type} [Finite α] [Finite β] [DecidableEq I] [Fintype I]
  [DecidableEq J] [Fintype J]
noncomputable section
mutual
theorem root_iff (e : α ≃ β) (v : I ≃ J) (L : α → I) (L' : β → J)
    (hl : ∀ x, L' (e x) = v (L x)) (M : Matching α) (r : I) :
    (∀ i, Relation.EqvGen (Link L M) r i) ↔
      (∀ j, Relation.EqvGen (Link L' (relabelMatching e M)) (v r) j) := by
  constructor
  · intro h j
    obtain ⟨i,rfl⟩ := v.surjective j
    exact (path_iff e v L L' hl M r i).mp (h i)
  · intro h i
    exact (path_iff e v L L' hl M r i).mpr (h (v i))
theorem af:0=0:=rfl
end
def rootEquiv (e : α ≃ β) (v : I ≃ J) (L : α → I) (L' : β → J)
    (hl : ∀ x, L' (e x) = v (L x)) (r : I) :
    ConnectedMatching L r ≃ ConnectedMatching L' (v r) :=
  Equiv.subtypeEquiv (matchingRelabelEquiv e) (fun M => root_iff e v L L' hl M r)
end
end U4MapConnectedRelabel
namespace U4MapMergeConnectivity
open Polynomial Equiv U4MapMatching U4MapMergeCoordinates U4MapRootCut U4MapGenusWeight
  U4MapContraction U4MapContractionRemain
variable {β : Type} [DecidableEq β] [Fintype β]
noncomputable section
mutual
theorem merge_rotation (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (R : Perm β)
    (x : Remaining (rootDart n m hn : Fin n ⊕ (Fin m ⊕ β)) (partnerDart n m hm)) :
    mergeEquiv n m hn hm (remainingRotation (parentRotation n m R) (rootDart n m hn)
      (partnerDart n m hm) x) = childRotation n m R (mergeEquiv n m hn hm x) := by
  let e := mergeEquiv (β := β) n m hn hm
  apply e.symm.injective
  rw [e.symm_apply_apply]
  apply Subtype.ext
  have h := merge_rotation_inverse n m hn hm R (e x)
  have hx : mergeInv n m hn hm (e x) = x := e.left_inv x
  rw [hx] at h
  exact h
theorem ae:0=0:=rfl
end
mutual
theorem correction_merge (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (R : Perm β) :
    correction (parentRotation n m R) (rootDart n m hn) (partnerDart n m hm) =
      if n + m - 2 = 0 then 1 else 0 := by
  have hba : parentRotation n m R (partnerDart n m hm) ≠ rootDart n m hn := by
    simp [parentRotation,rootDart,partnerDart]
  have hab : parentRotation n m R (rootDart n m hn) ≠ partnerDart n m hm := by
    simp [parentRotation,rootDart,partnerDart]
  have hroot : parentRotation n m R (rootDart n m hn) = rootDart n m hn ↔ n = 1 := by
    constructor
    · intro h
      by_contra hn1
      exact U4MapLoopCoordinates.rotate_ne_self (by omega) _ (Sum.inl.inj h)
    · intro h
      subst n
      simp [parentRotation,rootDart,finRotate_one]
  have hpartner : parentRotation n m R (partnerDart n m hm) = partnerDart n m hm ↔ m = 1 := by
    constructor
    · intro h
      by_contra hm1
      exact U4MapLoopCoordinates.rotate_ne_self (by omega) _ (Sum.inl.inj (Sum.inr.inj h))
    · intro h
      subst m
      simp [parentRotation,partnerDart,finRotate_one]
  have hzero : (n = 1 ∧ m = 1) ↔ n + m - 2 = 0 := by omega
  simp only [correction,if_neg hba,if_neg hab,zero_add,hroot,hpartner,hzero]
theorem af:0=0:=rfl
end
mutual
theorem merge_weight (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (R : Perm β)
    (M : Matching (Fin n ⊕ (Fin m ⊕ β)))
    (h : M (rootDart n m hn) = partnerDart n m hm) (j : ℤ) (z : ℕ) :
    weight (parentRotation n m R) M j z =
      weight (childRotation n m R) (cutMatching n m hn hm M h) (j - 1)
        (z + if n + m - 2 = 0 then 1 else 0) := by
  have hw := cut_weight (parentRotation n m R) M (rootDart n m hn) (partnerDart n m hm)
    (root_ne_partner n m hn hm) h j (j-1) z
  have he : 2 + 2 * (j-1) - 2 * j = 0 := by ring
  rw [he,HahnSeries.single_zero_one,one_mul,correction_merge] at hw
  rw [weight_relabel (mergeEquiv n m hn hm) _ _ (merge_rotation n m hn hm R)] at hw
  exact hw
theorem ag:0=0:=rfl
end
end
end U4MapMergeConnectivity
namespace U4MapCanonicalBoundary
open Equiv U4MapMatching U4MapComponents U4MapRootCut U4MapGenusWeight U4MapFiberSum
  U4MapLoopCoordinates U4MapLoopConnectivity U4MapTwoRoots
variable {I : Type} [Fintype I] [DecidableEq I]
noncomputable section
def headFunction (n0 : ℕ) (n : I → ℕ) (M : Matching (Fin n0 ⊕ Darts n)) : LS := by
  classical
  exact if (∀ i, Relation.EqvGen (Link (vertexLabel Sigma.fst) M) none i) then
    weight (parentRotation n0 (rotation n)) M ((Fintype.card I + 1 : ℕ) : ℤ)
      ((if n0 = 0 then 1 else 0) + zeros n) else 0
mutual
theorem headCount_allSum (n0 : ℕ) (n : I → ℕ) : headCount n0 n = allSum (headFunction n0 n) := by
  classical
  have h := allSum_subtype
    (fun M : Matching (Fin n0 ⊕ Darts n) =>
      ∀ i, Relation.EqvGen (Link (vertexLabel Sigma.fst) M) none i)
    (fun M => weight (parentRotation n0 (rotation n)) M ((Fintype.card I + 1 : ℕ) : ℤ)
      ((if n0 = 0 then 1 else 0) + zeros n))
  exact h.symm
theorem ak:0=0:=rfl
end
mutual
theorem headCount_partner (n0 : ℕ) (hn : 0 < n0) (n : I → ℕ) :
    headCount n0 n = ∑ b : Fin n0 ⊕ Darts n,
      fiberSum (Sum.inl (⟨0,hn⟩ : Fin n0)) b (headFunction n0 n) := by
  rw [headCount_allSum,allSum_fiber]
theorem al:0=0:=rfl
end
mutual
theorem loop_fiber (n0 : ℕ) (hn : 2 ≤ n0) (k : Fin (n0-1)) (n : I → ℕ) :
    fiberSum (rootDart n0 hn) (partnerDart n0 hn k) (headFunction n0 n) =
      bridgedSum (vertexLabel (vertexLabel Sigma.fst)) none (some none)
        (fun N => HahnSeries.single 4 (1 : ℚ) *
          weight (childRotation n0 k (rotation n)) N (((Fintype.card I+1 : ℕ) : ℤ)+1)
            (zeros n + ((if k.val = 0 then 1 else 0) + (if n0-k.val-2 = 0 then 1 else 0)))) := by
  classical
  let P := fun N : Matching (Fin k.val ⊕ (Fin (n0-k.val-2) ⊕ Darts n)) =>
    ∀ i, Relation.EqvGen (bridge (Link (vertexLabel (vertexLabel Sigma.fst)) N) none (some none)) none i
  let w := fun N : Matching (Fin k.val ⊕ (Fin (n0-k.val-2) ⊕ Darts n)) =>
    HahnSeries.single 4 (1 : ℚ) *
      weight (childRotation n0 k (rotation n)) N (((Fintype.card I+1 : ℕ) : ℤ)+1)
        (zeros n + ((if k.val = 0 then 1 else 0) + (if n0-k.val-2 = 0 then 1 else 0)))
  have hsum : allSum (fun N => if P N then w N else 0) =
      bridgedSum (vertexLabel (vertexLabel Sigma.fst)) none (some none) w :=
    allSum_subtype P w
  rw [← hsum]
  unfold fiberSum allSum
  letI : Fintype (Matching (Fin k.val ⊕ (Fin (n0-k.val-2) ⊕ Darts n))) := Fintype.ofFinite _
  apply Fintype.sum_equiv ((removePairEquiv (rootDart n0 hn) (partnerDart n0 hn k)
    (root_ne_partner n0 hn k)).trans (matchingRelabelEquiv (loopEquiv n0 hn k)))
  intro M
  change headFunction n0 n M.val = if P (cutMatching n0 hn k M.val M.2) then
    w (cutMatching n0 hn k M.val M.2) else 0
  have hc := loop_connected_iff Sigma.fst n0 hn k M.val M.2
  have hw := loop_weight n0 hn k (rotation n) M.val M.2 (((Fintype.card I+1 : ℕ) : ℤ)) (zeros n)
  unfold headFunction
  simp only [show n0 ≠ 0 by omega,if_false,zero_add]
  by_cases h : ∀ i, Relation.EqvGen (Link (vertexLabel Sigma.fst) M.val) none i
  · rw [if_pos h,if_pos (hc.mp h)]
    exact hw
  · rw [if_neg h,if_neg (fun ht => h (hc.mpr ht))]
theorem am:0=0:=rfl
end
end
end U4MapCanonicalBoundary
namespace U4MapCanonicalBoundary
open Equiv U4MapMatching U4MapLoopConnectivity U4MapRootCut
variable {I : Type} [Fintype I] [DecidableEq I]
noncomputable section
def splitVertex (i : I) : I ≃ Option {j : I // j ≠ i} where
  toFun j := if h : j = i then none else some ⟨j,h⟩
  invFun j := match j with
    | none => i
    | some j => j.val
  left_inv j := by by_cases h : j = i <;> simp [h]
  right_inv j := by
    cases j with
    | none => simp
    | some j => simp [j.2]
def pivotDarts (n : I → ℕ) (i : I) :
    Darts n ≃ Fin (n i) ⊕ Darts (fun j : {j : I // j ≠ i} => n j.val) where
  toFun x := if h : x.1 = i then Sum.inl (Fin.cast (congrArg n h) x.2)
    else Sum.inr ⟨⟨x.1,h⟩,x.2⟩
  invFun x := match x with
    | Sum.inl k => ⟨i,k⟩
    | Sum.inr ⟨j,k⟩ => ⟨j.val,k⟩
  left_inv x := by
    rcases x with ⟨j,k⟩
    by_cases h : j = i
    · subst j
      simp
    · simp only [dif_neg h]
  right_inv x := by
    cases x with
    | inl k => simp
    | inr x =>
      rcases x with ⟨j,k⟩
      simp only [dif_neg j.2]
mutual
theorem pivot_rotation (n : I → ℕ) (i : I) (x : Darts n) :
    pivotDarts n i (rotation n x) =
      U4MapLoopCoordinates.parentRotation (n i) (rotation (fun j : {j : I // j ≠ i} => n j.val))
        (pivotDarts n i x) := by
  rcases x with ⟨j,k⟩
  by_cases h : j = i
  · subst j
    simp [pivotDarts,rotation,U4MapLoopCoordinates.parentRotation]
  · simp [pivotDarts,rotation,U4MapLoopCoordinates.parentRotation,h]
theorem an:0=0:=rfl
end
mutual
theorem pivot_label (n : I → ℕ) (i : I) (x : Darts n) :
    vertexLabel Sigma.fst (pivotDarts n i x) = splitVertex i x.1 := by
  rcases x with ⟨j,k⟩
  by_cases h : j = i <;> simp [pivotDarts,splitVertex,h,vertexLabel]
theorem ao:0=0:=rfl
end
mutual
theorem pivot_card (i : I) : Fintype.card I = Fintype.card {j : I // j ≠ i} + 1 := by
  have h := Fintype.card_congr (splitVertex i)
  simpa only [Fintype.card_option] using h
theorem ap:0=0:=rfl
end
mutual
theorem pivot_zeros (n : I → ℕ) (i : I) :
    zeros n = (if n i = 0 then 1 else 0) + zeros (fun j : {j : I // j ≠ i} => n j.val) := by
  have h := (splitVertex i).symm.sum_comp (fun j => if n j = 0 then 1 else 0)
  rw [Fintype.sum_option] at h
  exact h.symm
theorem aq:0=0:=rfl
end
def headPivot (n0 : ℕ) (n : I → ℕ) (i : I) :
    Fin n0 ⊕ Darts n ≃ Fin n0 ⊕
      (Fin (n i) ⊕ Darts (fun j : {j : I // j ≠ i} => n j.val)) :=
  Equiv.sumCongr (Equiv.refl _) (pivotDarts n i)
mutual
theorem headPivot_rotation (n0 : ℕ) (n : I → ℕ) (i : I) (x : Fin n0 ⊕ Darts n) :
    headPivot n0 n i (U4MapLoopCoordinates.parentRotation n0 (rotation n) x) =
      U4MapMergeCoordinates.parentRotation n0 (n i)
        (rotation (fun j : {j : I // j ≠ i} => n j.val)) (headPivot n0 n i x) := by
  cases x with
  | inl k => rfl
  | inr x => exact congrArg Sum.inr (pivot_rotation n i x)
theorem ar:0=0:=rfl
end
mutual
theorem headPivot_label (n0 : ℕ) (n : I → ℕ) (i : I) (x : Fin n0 ⊕ Darts n) :
    vertexLabel (vertexLabel Sigma.fst) (headPivot n0 n i x) =
      (Equiv.optionCongr (splitVertex i)) (vertexLabel Sigma.fst x) := by
  cases x with
  | inl k => rfl
  | inr x => exact congrArg some (pivot_label n i x)
theorem as:0=0:=rfl
end
end
end U4MapCanonicalBoundary
namespace U4MapGenusSeries
open PowerSeries
noncomputable section
abbrev PS := PowerSeries ℚ
abbrev LS := HahnSeries ℤ ℚ
def subst4 : PS →ₐ[ℚ] PS :=
  PowerSeries.substAlgHom (a := (PowerSeries.X : PS)^4) (PowerSeries.HasSubst.X_pow (by norm_num))
def embed4 : PS →+* LS := (HahnSeries.ofPowerSeries ℤ ℚ).comp subst4.toRingHom
mutual
theorem embed4_coeff (P : PS) (g : ℕ) :
    (embed4 P).coeff (4 * (g : ℤ)) = PowerSeries.coeff g P := by
  rw [show 4 * (g : ℤ) = ((4*g : ℕ) : ℤ) by push_cast; rfl]
  change (HahnSeries.ofPowerSeries ℤ ℚ (subst4 P)).coeff ((4*g : ℕ) : ℤ) = _
  rw [HahnSeries.ofPowerSeries_apply_coeff]
  rw [subst4,PowerSeries.coe_substAlgHom]
  rw [PowerSeries.coeff_subst_X_pow (by norm_num)]
  simp
theorem aa:0=0:=rfl
end
mutual
theorem embed4_injective : Function.Injective embed4 := by
  intro P Q h
  apply PowerSeries.ext
  intro g
  rw [← embed4_coeff P g,← embed4_coeff Q g,h]
theorem ab:0=0:=rfl
end
mutual
theorem embed4_X : embed4 (PowerSeries.X : PS) = HahnSeries.single 4 (1 : ℚ) := by
  change HahnSeries.ofPowerSeries ℤ ℚ (subst4 PowerSeries.X) = _
  rw [subst4,PowerSeries.substAlgHom_X,HahnSeries.ofPowerSeries_X_pow]
  norm_num
theorem ac:0=0:=rfl
end
def ofMemRange (f : LS) (hf : f ∈ embed4.rangeS) : PS := Classical.choose hf
abbrev embed4_ofMemRange (f : LS) (hf : f ∈ embed4.rangeS) : embed4 (ofMemRange f hf) = f :=
  Classical.choose_spec hf
end
end U4MapGenusSeries
namespace U4MapMarkedBoundary
open Equiv
noncomputable section
structure Boundary where
  Tail : Type
  finiteTail : Fintype Tail
  decEqTail : DecidableEq Tail
  root : ℕ
  degree : Tail → ℕ
instance (B : Boundary) : Fintype B.Tail := B.finiteTail
instance (B : Boundary) : DecidableEq B.Tail := B.decEqTail
def total (B : Boundary) : ℕ := B.root + ∑ i, B.degree i
def merge (B : Boundary) (i : B.Tail) : Boundary where
  Tail := {j : B.Tail // j ≠ i}
  finiteTail := inferInstance
  decEqTail := inferInstance
  root := B.root + B.degree i - 2
  degree j := B.degree j.val
def loop (B : Boundary) (a : ℕ) : Boundary where
  Tail := Option B.Tail
  finiteTail := inferInstance
  decEqTail := inferInstance
  root := a
  degree i := match i with
    | none => B.root-a-2
    | some j => B.degree j
def left (B : Boundary) (S : Finset B.Tail) (a : ℕ) : Boundary where
  Tail := S
  finiteTail := inferInstance
  decEqTail := inferInstance
  root := a
  degree j := B.degree j.val
def right (B : Boundary) (S : Finset B.Tail) (b : ℕ) : Boundary where
  Tail := {j : B.Tail // j ∉ S}
  finiteTail := inferInstance
  decEqTail := inferInstance
  root := b
  degree j := B.degree j.val
mutual
theorem sum_without (B : Boundary) (i : B.Tail) :
    (∑ j : {j : B.Tail // j ≠ i}, B.degree j.val) + B.degree i = ∑ j, B.degree j := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.erase i) (by simp) B.degree]
  exact Finset.sum_erase_add _ _ (Finset.mem_univ i)
theorem aa:0=0:=rfl
end
mutual
theorem total_merge (B : Boundary) (i : B.Tail) (hr : 0 < B.root) (hi : 0 < B.degree i) :
    total (merge B i) + 2 = total B := by
  have hs := sum_without B i
  dsimp only [total,merge]
  omega
theorem ab:0=0:=rfl
end
mutual
theorem total_loop (B : Boundary) (a : ℕ) (ha : a < B.root-1) :
    total (loop B a) + 2 = total B := by
  dsimp only [total,loop]
  rw [Fintype.sum_option]
  dsimp only
  omega
theorem ac:0=0:=rfl
end
mutual
theorem total_partition (B : Boundary) (S : Finset B.Tail) (a b : ℕ) :
    total (left B S a) + total (right B S b) = a+b+∑ i, B.degree i := by
  have hs := (Equiv.sumCompl (fun i : B.Tail => i ∈ S)).sum_comp B.degree
  rw [Fintype.sum_sum_type] at hs
  change (∑ i : S, B.degree i.val) + (∑ i : {i : B.Tail // i ∉ S}, B.degree i.val) = ∑ i, B.degree i at hs
  dsimp only [total,left,right]
  omega
theorem ad:0=0:=rfl
end
variable {R : Type} [CommSemiring R]
def mergeSource (C : Boundary → R) (B : Boundary) : R :=
  ∑ i : B.Tail, (B.degree i : R) * C (merge B i)
def loopSource (C : Boundary → R) (q : R) (B : Boundary) : R :=
  ∑ a ∈ Finset.range (B.root-1),
    (q * C (loop B a) + ∑ S : Finset B.Tail, C (left B S a) * C (right B S (B.root-a-2)))
structure System (q : R) (C : Boundary → R) : Prop where
  zero (B : Boundary) (h : B.root = 0) : C B = if Fintype.card B.Tail = 0 then 1 else 0
  step (B : Boundary) (h : 0 < B.root) : C B = mergeSource C B + loopSource C q B
mutual
theorem unique {q : R} {C D : Boundary → R} (hC : System q C) (hD : System q D) : C = D := by
  classical
  have H : ∀ N B, total B = N → C B = D B := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro B htotal
      have low : ∀ T : Boundary, total T < N → C T = D T := by
        intro T hT
        exact ih (total T) hT T rfl
      by_cases hr0 : B.root = 0
      · rw [hC.zero B hr0,hD.zero B hr0]
      · have hr : 0 < B.root := Nat.pos_of_ne_zero hr0
        rw [hC.step B hr,hD.step B hr]
        apply congrArg₂ (·+·)
        · unfold mergeSource
          apply Finset.sum_congr rfl
          intro i hi
          by_cases hm : B.degree i = 0
          · simp [hm]
          · have ht := total_merge B i hr (Nat.pos_of_ne_zero hm)
            rw [low (merge B i) (by omega)]
        · unfold loopSource
          apply Finset.sum_congr rfl
          intro a ha
          have ha' := Finset.mem_range.mp ha
          have ht := total_loop B a ha'
          rw [low (loop B a) (by omega)]
          congr 1
          apply Finset.sum_congr rfl
          intro S hS
          have hs := total_partition B S a (B.root-a-2)
          have hb : a + (B.root-a-2) + 2 = B.root := by omega
          have hl : total (left B S a) < N := by dsimp only [total] at htotal; omega
          have hr : total (right B S (B.root-a-2)) < N := by dsimp only [total] at htotal; omega
          rw [low _ hl,low _ hr]
  funext B
  exact H (total B) B rfl
theorem ae:0=0:=rfl
end
mutual
theorem map_mergeSource {S : Type} [CommSemiring S] (f : R →+* S) (C : Boundary → R) (B : Boundary) :
    f (mergeSource C B) = mergeSource (fun T => f (C T)) B := by
  simp only [mergeSource,map_sum,map_mul,map_natCast]
theorem af:0=0:=rfl
end
mutual
theorem map_loopSource {S : Type} [CommSemiring S] (f : R →+* S) (C : Boundary → R) (q : R) (B : Boundary) :
    f (loopSource C q B) = loopSource (fun T => f (C T)) (f q) B := by
  simp only [loopSource,map_sum,map_add,map_mul]
theorem ag:0=0:=rfl
end
mutual
theorem System.map {q : R} {C : Boundary → R} (hC : System q C)
    {S : Type} [CommSemiring S] (f : R →+* S) : System (f q) (fun B => f (C B)) where
  zero B h := by rw [hC.zero B h]; split_ifs <;> simp
  step B h := by rw [hC.step B h,map_add,map_mergeSource,map_loopSource]
theorem ah:0=0:=rfl
end
end
end U4MapMarkedBoundary
namespace U4MapCanonicalBoundary
open Equiv U4MapMatching U4MapComponents U4MapRootCut U4MapGenusWeight U4MapFiberSum
  U4MapLoopConnectivity U4MapConnectedRelabel
variable {I : Type} [Fintype I] [DecidableEq I]
noncomputable section
def twoHeadFunction (n0 m : ℕ) (n : I → ℕ)
    (M : Matching (Fin n0 ⊕ (Fin m ⊕ Darts n))) : LS := by
  classical
  exact if (∀ i, Relation.EqvGen (Link (vertexLabel (vertexLabel Sigma.fst)) M) none i) then
    weight (U4MapMergeCoordinates.parentRotation n0 m (rotation n)) M
      ((Fintype.card I + 2 : ℕ) : ℤ)
      ((if n0=0 then 1 else 0)+(if m=0 then 1 else 0)+zeros n) else 0
mutual
theorem merge_fiber (n0 m : ℕ) (hn : 0 < n0) (hm : 0 < m) (n : I → ℕ) :
    fiberSum (U4MapMergeCoordinates.rootDart n0 m hn)
      (U4MapMergeCoordinates.partnerDart n0 m hm) (twoHeadFunction n0 m n) =
        headCount (n0+m-2) n := by
  classical
  rw [headCount_allSum]
  letI : Fintype (Matching (Fin (n0+m-2) ⊕ Darts n)) := Fintype.ofFinite _
  unfold fiberSum allSum
  apply Fintype.sum_equiv ((removePairEquiv
    (U4MapMergeCoordinates.rootDart n0 m hn)
    (U4MapMergeCoordinates.partnerDart n0 m hm)
    (U4MapMergeCoordinates.root_ne_partner n0 m hn hm)).trans
      (matchingRelabelEquiv (U4MapMergeCoordinates.mergeEquiv (β := Darts n) n0 m hn hm)))
  intro M
  change twoHeadFunction n0 m n M.val =
    headFunction (n0+m-2) n (U4MapMergeConnectivity.cutMatching n0 m hn hm M.val M.2)
  have hc := U4MapMergeConnectivity.merge_connected_iff Sigma.fst n0 m hn hm M.val M.2
  have hw := U4MapMergeConnectivity.merge_weight n0 m hn hm (rotation n) M.val M.2
    (((Fintype.card I+2 : ℕ) : ℤ)) (zeros n)
  have hj : (((Fintype.card I+2 : ℕ) : ℤ))-1 = ((Fintype.card I+1 : ℕ) : ℤ) := by omega
  unfold twoHeadFunction headFunction
  simp only [if_neg (Nat.ne_of_gt hn),if_neg (Nat.ne_of_gt hm),zero_add]
  by_cases h : ∀ i, Relation.EqvGen (Link (vertexLabel (vertexLabel Sigma.fst)) M.val) none i
  · rw [if_pos h,if_pos (hc.mp h)]
    simpa only [hj,Nat.add_comm,U4MapMergeCoordinates.childRotation,U4MapLoopCoordinates.parentRotation] using hw
  · rw [if_neg h,if_neg (fun h' => h (hc.mpr h'))]
theorem au:0=0:=rfl
end
mutual
theorem headPivot_function (n0 : ℕ) (n : I → ℕ) (i : I) (M : Matching (Fin n0 ⊕ Darts n)) :
    headFunction n0 n M = twoHeadFunction n0 (n i) (fun j : {j : I // j ≠ i} => n j.val)
      (relabelMatching (headPivot n0 n i) M) := by
  classical
  have hc := root_iff (headPivot n0 n i) (Equiv.optionCongr (splitVertex i))
    (vertexLabel Sigma.fst) (vertexLabel (vertexLabel Sigma.fst)) (headPivot_label n0 n i) M none
  change (∀ j, Relation.EqvGen (Link (vertexLabel Sigma.fst) M) none j) ↔
    (∀ j, Relation.EqvGen (Link (vertexLabel (vertexLabel Sigma.fst))
      (relabelMatching (headPivot n0 n i) M)) none j) at hc
  have hw := weight_relabel (headPivot n0 n i) _ _ (headPivot_rotation n0 n i) M
    (((Fintype.card I+1 : ℕ) : ℤ)) ((if n0=0 then 1 else 0)+zeros n)
  have hj : Fintype.card I+1 = Fintype.card {j : I // j ≠ i}+2 := by have h := pivot_card i; omega
  unfold headFunction twoHeadFunction
  by_cases h : ∀ j, Relation.EqvGen (Link (vertexLabel Sigma.fst) M) none j
  · rw [if_pos h,if_pos (hc.mp h),hw,hj,pivot_zeros n i]
    simp only [Nat.add_assoc]
  · rw [if_neg h,if_neg (fun h' => h (hc.mpr h'))]
theorem av:0=0:=rfl
end
mutual
theorem headPivot_fiber (n0 : ℕ) (hn : 0 < n0) (n : I → ℕ) (i : I) (t : Fin (n i)) :
    fiberSum (Sum.inl (⟨0,hn⟩ : Fin n0)) (Sum.inr (⟨i,t⟩ : Darts n)) (headFunction n0 n) =
      fiberSum (Sum.inl (⟨0,hn⟩ : Fin n0)) (Sum.inr (Sum.inl t))
        (twoHeadFunction n0 (n i) (fun j : {j : I // j ≠ i} => n j.val)) := by
  have h := fiberSum_relabel (headPivot n0 n i) (Sum.inl (⟨0,hn⟩ : Fin n0))
    (Sum.inr (⟨i,t⟩ : Darts n)) (headFunction n0 n)
    (twoHeadFunction n0 (n i) (fun j : {j : I // j ≠ i} => n j.val)) (headPivot_function n0 n i)
  have ha : headPivot n0 n i (Sum.inl (⟨0,hn⟩ : Fin n0)) = Sum.inl (⟨0,hn⟩ : Fin n0) := rfl
  have hb : headPivot n0 n i (Sum.inr (⟨i,t⟩ : Darts n)) = Sum.inr (Sum.inl t) := by
    simp [headPivot,pivotDarts]
  simpa only [ha,hb] using h
theorem ax:0=0:=rfl
end
def twoHeadShift (n0 m : ℕ) [NeZero m] (n : I → ℕ) (t : Fin m) :
    Perm (Fin n0 ⊕ (Fin m ⊕ Darts n)) :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.addRight t) (Equiv.refl _))
mutual
theorem twoHeadShift_rotation (n0 m : ℕ) [NeZero m] (n : I → ℕ) (t : Fin m)
    (x : Fin n0 ⊕ (Fin m ⊕ Darts n)) :
    twoHeadShift n0 m n t (U4MapMergeCoordinates.parentRotation n0 m (rotation n) x) =
      U4MapMergeCoordinates.parentRotation n0 m (rotation n) (twoHeadShift n0 m n t x) := by
  cases x with
  | inl k => rfl
  | inr x =>
    cases x with
    | inl k =>
      change Sum.inr (Sum.inl ((finRotate m k)+t)) = Sum.inr (Sum.inl (finRotate m (k+t)))
      rw [finRotate_apply,finRotate_apply]
      congr 2
      ac_rfl
    | inr x => rfl
theorem ay:0=0:=rfl
end
mutual
theorem twoHeadShift_function (n0 m : ℕ) [NeZero m] (n : I → ℕ) (t : Fin m)
    (M : Matching (Fin n0 ⊕ (Fin m ⊕ Darts n))) :
    twoHeadFunction n0 m n M = twoHeadFunction n0 m n (relabelMatching (twoHeadShift n0 m n t) M) := by
  classical
  have hl : ∀ x, vertexLabel (vertexLabel Sigma.fst) (twoHeadShift n0 m n t x) =
      (Equiv.refl (Option (Option I))) (vertexLabel (vertexLabel Sigma.fst) x) := by
    intro x
    cases x with
    | inl k => rfl
    | inr x => cases x <;> rfl
  have hc := root_iff (twoHeadShift n0 m n t) (Equiv.refl (Option (Option I))) _ _ hl M none
  change (∀ j, Relation.EqvGen (Link (vertexLabel (vertexLabel Sigma.fst)) M) none j) ↔
    (∀ j, Relation.EqvGen (Link (vertexLabel (vertexLabel Sigma.fst))
      (relabelMatching (twoHeadShift n0 m n t) M)) none j) at hc
  have hw := weight_relabel (twoHeadShift n0 m n t) _ _ (twoHeadShift_rotation n0 m n t) M
    (((Fintype.card I+2 : ℕ) : ℤ)) ((if n0=0 then 1 else 0)+(if m=0 then 1 else 0)+zeros n)
  unfold twoHeadFunction
  by_cases h : ∀ i, Relation.EqvGen (Link (vertexLabel (vertexLabel Sigma.fst)) M) none i
  · rw [if_pos h,if_pos (hc.mp h),hw]
  · rw [if_neg h,if_neg (fun h' => h (hc.mpr h'))]
theorem ba:0=0:=rfl
end
mutual
theorem merge_fiber_any (n0 m : ℕ) (hn : 0 < n0) (hm : 0 < m) (n : I → ℕ) (t : Fin m) :
    fiberSum (Sum.inl (⟨0,hn⟩ : Fin n0)) (Sum.inr (Sum.inl t)) (twoHeadFunction n0 m n) =
      headCount (n0+m-2) n := by
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have h := fiberSum_relabel (twoHeadShift n0 m n t)
    (U4MapMergeCoordinates.rootDart n0 m hn) (U4MapMergeCoordinates.partnerDart n0 m hm)
    (twoHeadFunction n0 m n) (twoHeadFunction n0 m n) (twoHeadShift_function n0 m n t)
  have ha : twoHeadShift n0 m n t (U4MapMergeCoordinates.rootDart n0 m hn) = Sum.inl (⟨0,hn⟩ : Fin n0) := rfl
  have hb : twoHeadShift n0 m n t (U4MapMergeCoordinates.partnerDart n0 m hm) = Sum.inr (Sum.inl t) := by
    change Sum.inr (Sum.inl ((⟨0,hm⟩ : Fin m)+t)) = Sum.inr (Sum.inl t)
    simp
  rw [ha,hb,merge_fiber n0 m hn hm n] at h
  exact h.symm
theorem bb:0=0:=rfl
end
mutual
theorem cross_fiber_sum (n0 : ℕ) (hn : 0 < n0) (n : I → ℕ) (i : I) :
    (∑ t : Fin (n i), fiberSum (Sum.inl (⟨0,hn⟩ : Fin n0))
      (Sum.inr (⟨i,t⟩ : Darts n)) (headFunction n0 n)) =
      (n i : LS)*headCount (n0+n i-2) (fun j : {j : I // j ≠ i} => n j.val) := by
  classical
  by_cases hm : n i = 0
  · letI : IsEmpty (Fin (n i)) := ⟨fun t => by have ht := t.isLt; omega⟩
    simp only [Fintype.sum_empty,hm,Nat.cast_zero,zero_mul]
  · have hp := Nat.pos_of_ne_zero hm
    simp_rw [headPivot_fiber n0 hn n i,merge_fiber_any n0 (n i) hn hp]
    simp
theorem bc:0=0:=rfl
end
end
end U4MapCanonicalBoundary
namespace U4MapCanonicalBoundary
open Equiv U4MapMatching U4MapComponents U4MapRootCut U4MapGenusWeight
  U4MapComponentWeights U4MapConnectedRelabel U4MapSubsetConnected
variable {I : Type} [Fintype I] [DecidableEq I]
noncomputable section
mutual
theorem count_connected (n : I → ℕ) (r : I) :
    count n = connectedSum (Sigma.fst : Darts n → I) r
      (fun M => weight (rotation n) M (Fintype.card I : ℤ) (zeros n)) := by
  classical
  have hn : Fintype.card I ≠ 0 := Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨r⟩)
  unfold count connectedSum
  rw [if_neg hn]
  apply Fintype.sum_equiv (Equiv.subtypeEquivRight (fun M => connected_iff_root Sigma.fst M r))
  intro M
  rfl
theorem bd:0=0:=rfl
end
def insideConnectedEquiv (n : I → ℕ) (S : Finset I) (r : I) (hr : r ∈ S) :
    ConnectedOn (Sigma.fst : Darts n → I) S r ≃
      {M : Matching (Darts (fun i : S => n i.val)) // Connected Sigma.fst M} :=
  Equiv.subtypeEquiv (matchingRelabelEquiv (insideEquiv n S)) (fun M =>
    (root_on_iff Sigma.fst S r hr M).trans
      ((root_iff (insideEquiv n S) (Equiv.refl S) (subtypeLabel Sigma.fst S)
        Sigma.fst (fun _ => rfl) M ⟨r,hr⟩).trans
          (connected_iff_root Sigma.fst _ (⟨r,hr⟩ : S)).symm))
def outsideConnectedEquiv (n : I → ℕ) (S : Finset I) (r : I) (hr : r ∉ S) :
    ConnectedOff (Sigma.fst : Darts n → I) S r ≃
      {M : Matching (Darts (fun i : {i : I // i ∉ S} => n i.val)) // Connected Sigma.fst M} :=
  Equiv.subtypeEquiv (matchingRelabelEquiv (outsideEquiv n S)) (fun M =>
    (root_off_iff Sigma.fst S r hr M).trans
      ((root_iff (outsideEquiv n S) (Equiv.refl {i : I // i ∉ S}) (offLabel Sigma.fst S)
        Sigma.fst (fun _ => rfl) M ⟨r,hr⟩).trans
          (connected_iff_root Sigma.fst _ (⟨r,hr⟩ : {i : I // i ∉ S})).symm))
mutual
theorem insideSum_count (n : I → ℕ) (S : Finset I) (r : I) (hr : r ∈ S) :
    insideSum (Sigma.fst : Darts n → I) S r
      (fun P => weight (insideRotation Sigma.fst S (rotation n) (fun _ => rfl)) P
        (Fintype.card S : ℤ) (zeros (fun i : S => n i.val))) = count (fun i : S => n i.val) := by
  classical
  letI : Fintype (ConnectedOn (Sigma.fst : Darts n → I) S r) := Fintype.ofFinite _
  have hn : Fintype.card S ≠ 0 := Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨⟨r,hr⟩⟩)
  unfold insideSum count
  rw [if_neg hn]
  apply Fintype.sum_equiv (insideConnectedEquiv n S r hr)
  intro P
  exact weight_relabel (insideEquiv n S) _ _ (inside_rotation n S) P.val _ _
theorem be:0=0:=rfl
end
mutual
theorem outsideSum_count (n : I → ℕ) (S : Finset I) (r : I) (hr : r ∉ S) :
    outsideSum (Sigma.fst : Darts n → I) S r
      (fun Q => weight (outsideRotation Sigma.fst S (rotation n) (fun _ => rfl)) Q
        (Fintype.card {i : I // i ∉ S} : ℤ) (zeros (fun i : {i : I // i ∉ S} => n i.val))) =
      count (fun i : {i : I // i ∉ S} => n i.val) := by
  classical
  letI : Fintype (ConnectedOff (Sigma.fst : Darts n → I) S r) := Fintype.ofFinite _
  have hn : Fintype.card {i : I // i ∉ S} ≠ 0 := Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨⟨r,hr⟩⟩)
  unfold outsideSum count
  rw [if_neg hn]
  apply Fintype.sum_equiv (outsideConnectedEquiv n S r hr)
  intro Q
  exact weight_relabel (outsideEquiv n S) _ _ (outside_rotation n S) Q.val _ _
theorem bf:0=0:=rfl
end
mutual
theorem canonical_component_factor (n : I → ℕ) (r s : I) :
    bridgedSum (Sigma.fst : Darts n → I) r s
      (fun M => HahnSeries.single 4 (1 : ℚ) * weight (rotation n) M (Fintype.card I : ℤ) (zeros n)) =
        HahnSeries.single 4 (1 : ℚ) * count n +
        ∑ S : ProperSides r s, count (fun i : S.val => n i.val) *
          count (fun i : {i : I // i ∉ S.val} => n i.val) := by
  classical
  let wl := fun (S : Finset I) (P : Matching (Side (Sigma.fst : Darts n → I) S)) =>
    weight (insideRotation Sigma.fst S (rotation n) (fun _ => rfl)) P
      (Fintype.card S : ℤ) (zeros (fun i : S => n i.val))
  let wr := fun (S : Finset I) (Q : Matching (Other (Sigma.fst : Darts n → I) S)) =>
    weight (outsideRotation Sigma.fst S (rotation n) (fun _ => rfl)) Q
      (Fintype.card {i : I // i ∉ S} : ℤ) (zeros (fun i : {i : I // i ∉ S} => n i.val))
  have hw : ∀ S P Q, HahnSeries.single 4 (1 : ℚ) *
      weight (rotation n) (glue Sigma.fst S P Q) (Fintype.card I : ℤ) (zeros n) = wl S P * wr S Q := by
    intro S P Q
    have hc := Fintype.card_congr (Equiv.sumCompl (fun i : I => i ∈ S))
    rw [Fintype.card_sum] at hc
    have hc' : (Fintype.card S : ℤ) + (Fintype.card {i : I // i ∉ S} : ℤ) = (Fintype.card I : ℤ) := by omega
    have h := weight_glue (Sigma.fst : Darts n → I) S (rotation n) (fun _ => rfl) P Q
      (Fintype.card S : ℤ) (Fintype.card {i : I // i ∉ S} : ℤ)
      (zeros (fun i : S => n i.val)) (zeros (fun i : {i : I // i ∉ S} => n i.val))
    rw [hc',zeros_partition] at h
    exact h
  rw [bridgedSum_factor _ _ _ _ wl wr hw,connectedSum_factor,← count_connected n r]
  congr 1
  apply Finset.sum_congr rfl
  intro S hS
  rw [insideSum_count n S.val r S.2.1,outsideSum_count n S.val s S.2.2]
theorem bg:0=0:=rfl
end
end
end U4MapCanonicalBoundary
namespace U4MapConnectedRelabel
open Equiv U4MapMatching U4MapComponents U4MapRootCut U4MapTwoRoots U4MapRelationTransport
variable {α β I J : Type}
noncomputable section
mutual
theorem bridge_path_iff (e : α ≃ β) (v : I ≃ J) (L : α → I) (L' : β → J)
    (hl : ∀ x, L' (e x) = v (L x)) (M : Matching α) (r s i j : I) :
    Relation.EqvGen (bridge (Link L M) r s) i j ↔
      Relation.EqvGen (bridge (Link L' (relabelMatching e M)) (v r) (v s)) (v i) (v j) := by
  constructor
  · intro h
    apply push_path _ _ v ?_ h
    intro a b hab
    rcases hab with hab | ⟨rfl,rfl⟩
    · exact .rel _ _ (Or.inl ((link_iff e v L L' hl M a b).mp hab))
    · exact .rel _ _ (Or.inr ⟨rfl,rfl⟩)
  · intro h
    have he : ∀ a b, bridge (Link L' (relabelMatching e M)) (v r) (v s) a b →
        Relation.EqvGen (bridge (Link L M) r s) (v.symm a) (v.symm b) := by
      intro a b hab
      rcases hab with hab | ⟨rfl,rfl⟩
      · apply Relation.EqvGen.rel
        apply Or.inl
        apply (link_iff e v L L' hl M (v.symm a) (v.symm b)).mpr
        simpa only [Equiv.apply_symm_apply] using hab
      · simpa only [Equiv.symm_apply_apply] using
          (Relation.EqvGen.rel r s (Or.inr ⟨rfl,rfl⟩) : Relation.EqvGen (bridge (Link L M) r s) r s)
    simpa only [Equiv.symm_apply_apply] using push_path _ _ v.symm he h
theorem ag:0=0:=rfl
end
mutual
theorem bridged_root_iff (e : α ≃ β) (v : I ≃ J) (L : α → I) (L' : β → J)
    (hl : ∀ x, L' (e x) = v (L x)) (M : Matching α) (r s : I) :
    (∀ i, Relation.EqvGen (bridge (Link L M) r s) r i) ↔
      (∀ j, Relation.EqvGen (bridge (Link L' (relabelMatching e M)) (v r) (v s)) (v r) j) := by
  constructor
  · intro h j
    obtain ⟨i,rfl⟩ := v.surjective j
    exact (bridge_path_iff e v L L' hl M r s r i).mp (h i)
  · intro h i
    exact (bridge_path_iff e v L L' hl M r s r i).mpr (h (v i))
theorem ah:0=0:=rfl
end
def bridgedEquiv [Finite α] [Finite β] [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    (e : α ≃ β) (v : I ≃ J) (L : α → I) (L' : β → J)
    (hl : ∀ x, L' (e x) = v (L x)) (r s : I) :
    BridgedMatching L r s ≃ BridgedMatching L' (v r) (v s) :=
  Equiv.subtypeEquiv (matchingRelabelEquiv e) (fun M => bridged_root_iff e v L L' hl M r s)
mutual
theorem bridgedSum_relabel [Finite α] [Finite β] [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    (e : α ≃ β) (v : I ≃ J) (L : α → I) (L' : β → J)
    (hl : ∀ x, L' (e x) = v (L x)) (r s : I) {R : Type} [CommSemiring R]
    (w : Matching α → R) (w' : Matching β → R)
    (hw : ∀ M, w M = w' (relabelMatching e M)) :
    bridgedSum L r s w = bridgedSum L' (v r) (v s) w' := by
  classical
  letI : Fintype (BridgedMatching L r s) := Fintype.ofFinite _
  letI : Fintype (BridgedMatching L' (v r) (v s)) := Fintype.ofFinite _
  unfold bridgedSum
  apply Fintype.sum_equiv (bridgedEquiv e v L L' hl r s)
  intro M
  exact hw M.val
theorem ai:0=0:=rfl
end
end
end U4MapConnectedRelabel
namespace U4MapCanonicalBoundary
open Equiv U4MapMatching U4MapComponents U4MapRootCut U4MapGenusWeight
  U4MapLoopConnectivity U4MapConnectedRelabel U4MapTwoRoots
variable {I : Type} [Fintype I] [DecidableEq I]
noncomputable section
def twoHeadEquiv (a b : ℕ) (n : I → ℕ) :
    Darts (consDegree a (consDegree b n)) ≃ Fin a ⊕ (Fin b ⊕ Darts n) :=
  (headEquiv a (consDegree b n)).trans (Equiv.sumCongr (Equiv.refl _) (headEquiv b n))
mutual
theorem twoHead_rotation (a b : ℕ) (n : I → ℕ) (x : Darts (consDegree a (consDegree b n))) :
    twoHeadEquiv a b n (rotation (consDegree a (consDegree b n)) x) =
      U4MapLoopCoordinates.parentRotation a (U4MapLoopCoordinates.parentRotation b (rotation n))
        (twoHeadEquiv a b n x) := by
  rcases x with ⟨i,k⟩
  cases i with
  | none => rfl
  | some i => cases i <;> rfl
theorem bh:0=0:=rfl
end
mutual
theorem twoHead_label (a b : ℕ) (n : I → ℕ) (x : Darts (consDegree a (consDegree b n))) :
    vertexLabel (vertexLabel Sigma.fst) (twoHeadEquiv a b n x) = x.1 := by
  rcases x with ⟨i,k⟩
  cases i with
  | none => rfl
  | some i => cases i <;> rfl
theorem bi:0=0:=rfl
end
def tailSubset (S : Finset (Option (Option I))) : Finset I :=
  Finset.univ.filter (fun i => some (some i) ∈ S)
mutual
theorem mem_tailSubset (S : Finset (Option (Option I))) (i : I) :
    i ∈ tailSubset S ↔ some (some i) ∈ S := by simp [tailSubset]
theorem bj:0=0:=rfl
end
def fullSide (T : Finset I) : Finset (Option (Option I)) := by
  classical
  exact Finset.univ.filter (fun v =>
    match v with
    | none => True
    | some none => False
    | some (some i) => i ∈ T)
mutual
theorem mem_fullSide_some (T : Finset I) (i : I) : some (some i) ∈ fullSide T ↔ i ∈ T := by
  simp only [fullSide,Finset.mem_filter,Finset.mem_univ,true_and]
theorem bk:0=0:=rfl
end
def sideEquiv : ProperSides (none : Option (Option I)) (some none) ≃ Finset I where
  toFun S := tailSubset S.val
  invFun T := ⟨fullSide T,by simp [fullSide],by simp [fullSide]⟩
  left_inv S := by
    apply Subtype.ext
    apply Finset.ext
    intro v
    cases v with
    | none => simp [fullSide,S.2.1]
    | some v =>
      cases v with
      | none => simp [fullSide,S.2.2]
      | some i => rw [mem_fullSide_some,mem_tailSubset]
  right_inv T := by ext i; rw [mem_tailSubset,mem_fullSide_some]
def sideVertices (S : ProperSides (none : Option (Option I)) (some none)) :
    S.val ≃ Option (tailSubset S.val) where
  toFun v := match v with
    | ⟨none,h⟩ => none
    | ⟨some none,h⟩ => False.elim (S.2.2 h)
    | ⟨some (some i),h⟩ => some ⟨i,(mem_tailSubset S.val i).mpr h⟩
  invFun v := match v with
    | none => ⟨none,S.2.1⟩
    | some i => ⟨some (some i.val),(mem_tailSubset S.val i.val).mp i.2⟩
  left_inv v := by
    rcases v with ⟨v,h⟩
    cases v with
    | none => rfl
    | some v => cases v with
      | none => exact False.elim (S.2.2 h)
      | some i => rfl
  right_inv v := by cases v <;> rfl
def offVertices (S : ProperSides (none : Option (Option I)) (some none)) :
    {v : Option (Option I) // v ∉ S.val} ≃ Option {i : I // i ∉ tailSubset S.val} where
  toFun v := match v with
    | ⟨none,h⟩ => False.elim (h S.2.1)
    | ⟨some none,h⟩ => none
    | ⟨some (some i),h⟩ => some ⟨i,fun hi => h ((mem_tailSubset S.val i).mp hi)⟩
  invFun v := match v with
    | none => ⟨some none,S.2.2⟩
    | some i => ⟨some (some i.val),fun hi => i.2 ((mem_tailSubset S.val i.val).mpr hi)⟩
  left_inv v := by
    rcases v with ⟨v,h⟩
    cases v with
    | none => exact False.elim (h S.2.1)
    | some v => cases v <;> rfl
  right_inv v := by cases v <;> rfl
mutual
theorem side_count (a b : ℕ) (n : I → ℕ)
    (S : ProperSides (none : Option (Option I)) (some none)) :
    count (fun v : S.val => consDegree a (consDegree b n) v.val) =
      headCount a (fun i : tailSubset S.val => n i.val) := by
  rw [← count_reindex (sideVertices S).symm]
  have he : (fun v => consDegree a (consDegree b n) ((sideVertices S).symm v).val) =
      consDegree a (fun i : tailSubset S.val => n i.val) := by
    funext v
    cases v <;> rfl
  rw [he]
  exact count_cons _ _
theorem bl:0=0:=rfl
end
mutual
theorem off_count (a b : ℕ) (n : I → ℕ)
    (S : ProperSides (none : Option (Option I)) (some none)) :
    count (fun v : {v : Option (Option I) // v ∉ S.val} => consDegree a (consDegree b n) v.val) =
      headCount b (fun i : {i : I // i ∉ tailSubset S.val} => n i.val) := by
  rw [← count_reindex (offVertices S).symm]
  have he : (fun v => consDegree a (consDegree b n) ((offVertices S).symm v).val) =
      consDegree b (fun i : {i : I // i ∉ tailSubset S.val} => n i.val) := by
    funext v
    cases v <;> rfl
  rw [he]
  exact count_cons _ _
theorem bm:0=0:=rfl
end
mutual
theorem twoRoot_component_factor (a b : ℕ) (n : I → ℕ) :
    bridgedSum (vertexLabel (vertexLabel Sigma.fst)) none (some none)
      (fun M : Matching (Fin a ⊕ (Fin b ⊕ Darts n)) => HahnSeries.single 4 (1 : ℚ) *
        weight (U4MapLoopCoordinates.parentRotation a (U4MapLoopCoordinates.parentRotation b (rotation n))) M
          ((Fintype.card I+2 : ℕ) : ℤ)
          ((if a=0 then 1 else 0)+(if b=0 then 1 else 0)+zeros n)) =
      HahnSeries.single 4 (1 : ℚ) * headCount a (consDegree b n) +
      ∑ T : Finset I, headCount a (fun i : T => n i.val) *
        headCount b (fun i : {i : I // i ∉ T} => n i.val) := by
  classical
  have hw : ∀ M : Matching (Darts (consDegree a (consDegree b n))),
      HahnSeries.single 4 (1 : ℚ) * weight (rotation (consDegree a (consDegree b n))) M
        (Fintype.card (Option (Option I)) : ℤ) (zeros (consDegree a (consDegree b n))) =
      HahnSeries.single 4 (1 : ℚ) *
        weight (U4MapLoopCoordinates.parentRotation a (U4MapLoopCoordinates.parentRotation b (rotation n)))
          (relabelMatching (twoHeadEquiv a b n) M) ((Fintype.card I+2 : ℕ) : ℤ)
          ((if a=0 then 1 else 0)+(if b=0 then 1 else 0)+zeros n) := by
    intro M
    rw [weight_relabel (twoHeadEquiv a b n) _ _ (twoHead_rotation a b n),zeros_cons,zeros_cons]
    simp only [Fintype.card_option,Nat.add_assoc]
  have he := bridgedSum_relabel (twoHeadEquiv a b n) (Equiv.refl (Option (Option I)))
    Sigma.fst (vertexLabel (vertexLabel Sigma.fst)) (twoHead_label a b n) none (some none)
    (fun M => HahnSeries.single 4 (1 : ℚ) * weight (rotation (consDegree a (consDegree b n))) M
      (Fintype.card (Option (Option I)) : ℤ) (zeros (consDegree a (consDegree b n))))
    (fun M => HahnSeries.single 4 (1 : ℚ) *
      weight (U4MapLoopCoordinates.parentRotation a (U4MapLoopCoordinates.parentRotation b (rotation n))) M
        ((Fintype.card I+2 : ℕ) : ℤ)
        ((if a=0 then 1 else 0)+(if b=0 then 1 else 0)+zeros n)) hw
  simp only [Equiv.refl_apply] at he
  rw [← he]
  rw [canonical_component_factor,count_cons]
  congr 1
  apply Fintype.sum_equiv sideEquiv
  intro S
  rw [side_count,off_count]
  rfl
theorem bn:0=0:=rfl
end
end
end U4MapCanonicalBoundary
namespace U4MapCanonicalBoundary
open Equiv U4MapMatching U4MapComponents U4MapFiberSum U4MapGenusWeight
variable {I : Type} [Fintype I] [DecidableEq I]
noncomputable section
def loopTerm (a b : ℕ) (n : I → ℕ) : LS :=
  HahnSeries.single 4 (1 : ℚ) * headCount a (consDegree b n) +
    ∑ T : Finset I, headCount a (fun i : T => n i.val) *
      headCount b (fun i : {i : I // i ∉ T} => n i.val)
mutual
theorem loop_fiber_count (n0 : ℕ) (hn : 2 ≤ n0) (k : Fin (n0-1)) (n : I → ℕ) :
    fiberSum (U4MapLoopCoordinates.rootDart n0 hn) (U4MapLoopCoordinates.partnerDart n0 hn k)
      (headFunction n0 n) = loopTerm k.val (n0-k.val-2) n := by
  rw [loop_fiber]
  have h := twoRoot_component_factor k.val (n0-k.val-2) n
  have hj : (((Fintype.card I+1 : ℕ) : ℤ))+1 = ((Fintype.card I+2 : ℕ) : ℤ) := by omega
  have hz : zeros n + ((if k.val=0 then 1 else 0)+(if n0-k.val-2=0 then 1 else 0)) =
      (if k.val=0 then 1 else 0)+(if n0-k.val-2=0 then 1 else 0)+zeros n := by omega
  simpa only [loopTerm,U4MapLoopCoordinates.childRotation,U4MapLoopCoordinates.parentRotation,hj,hz] using h
theorem bo:0=0:=rfl
end
mutual
theorem root_fiber_sum (n0 : ℕ) (hn : 0 < n0) (n : I → ℕ) :
    (∑ t : Fin n0, fiberSum (Sum.inl (⟨0,hn⟩ : Fin n0)) (Sum.inl t) (headFunction n0 n)) =
      ∑ k : Fin (n0-1), loopTerm k.val (n0-k.val-2) n := by
  classical
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [Fin.sum_univ_succ]
  have hzero : fiberSum (Sum.inl (⟨0,hn⟩ : Fin (s+1))) (Sum.inl 0) (headFunction (s+1) n) = 0 :=
    fiberSum_self _ _
  rw [hzero,zero_add]
  simp only [Nat.succ_sub_one]
  by_cases hs : s = 0
  · subst s
    simp
  · apply Finset.sum_congr rfl
    intro k hk
    exact loop_fiber_count (s+1) (by omega) k n
theorem bp:0=0:=rfl
end
mutual
theorem headCount_tutte (n0 : ℕ) (hn : 0 < n0) (n : I → ℕ) :
    headCount n0 n =
      (∑ i : I, (n i : LS) * headCount (n0+n i-2) (fun j : {j : I // j ≠ i} => n j.val)) +
      ∑ a ∈ Finset.range (n0-1), loopTerm a (n0-a-2) n := by
  rw [headCount_partner n0 hn n,Fintype.sum_sum_type,Fintype.sum_sigma,root_fiber_sum]
  simp_rw [cross_fiber_sum n0 hn n]
  rw [Fin.sum_univ_eq_sum_range (fun a => loopTerm a (n0-a-2) n)]
  exact add_comm _ _
theorem bq:0=0:=rfl
end
def actual (B : U4MapMarkedBoundary.Boundary) : LS := headCount B.root B.degree
mutual
theorem actualSystem : U4MapMarkedBoundary.System (HahnSeries.single 4 (1 : ℚ)) actual where
  zero B h := by
    unfold actual
    rw [h,headCount_zero]
  step B h := by
    change headCount B.root B.degree = _
    rw [headCount_tutte B.root h B.degree]
    unfold U4MapMarkedBoundary.mergeSource U4MapMarkedBoundary.loopSource loopTerm
    dsimp only [actual,U4MapMarkedBoundary.merge,U4MapMarkedBoundary.loop,
      U4MapMarkedBoundary.left,U4MapMarkedBoundary.right]
    apply congrArg₂ (·+·)
    · apply Finset.sum_congr rfl
      intro i hi
      rfl
    · apply Finset.sum_congr rfl
      intro a ha
      apply congrArg₂ (·+·)
      · congr 1
        apply congrArg (headCount a)
        funext i
        cases i <;> rfl
      · apply Finset.sum_congr rfl
        intro S hS
        rfl
theorem br:0=0:=rfl
end
end
end U4MapCanonicalBoundary
namespace U4MapFaces
open Equiv
def IsMinimum {α : Type} (f : Perm α) (c : α → ℕ) (x : α) : Prop :=
  ∀ k : ℕ, c x ≤ c (((f : α → α)^[k]) x)
mutual
theorem sameCycle_iff_iterate {α : Type} [Finite α] (f : Perm α) (x y : α) :
    f.SameCycle x y ↔ ∃ k : ℕ, ((f : α → α)^[k]) x = y := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact ⟨k, by simpa only [Perm.coe_pow] using hk⟩
  · rintro ⟨k, rfl⟩
    simpa only [Perm.coe_pow] using (Perm.SameCycle.refl f x).pow_right (n := k)
theorem aa:0=0:=rfl
end
mutual
theorem minimum_iff_cycle_minimum {α : Type} [Finite α] (f : Perm α) (c : α → ℕ)
    (x : α) : IsMinimum f c x ↔ ∀ y, f.SameCycle x y → c x ≤ c y := by
  constructor
  · intro h y hy
    obtain ⟨k, rfl⟩ := (sameCycle_iff_iterate f x y).mp hy
    exact h k
  · intro h k
    exact h _ ((sameCycle_iff_iterate f x _).mpr ⟨k, rfl⟩)
theorem ab:0=0:=rfl
end
mutual
theorem exists_minimum {α : Type} [Finite α] (f : Perm α) (c : α → ℕ) (x : α) :
    ∃ y, f.SameCycle x y ∧ IsMinimum f c y := by
  classical
  have hex : ∃ n : ℕ, ∃ y, f.SameCycle x y ∧ c y = n :=
    ⟨c x, x, Perm.SameCycle.refl _ _, rfl⟩
  obtain ⟨y, hxy, hy⟩ := Nat.find_spec hex
  refine ⟨y, hxy, (minimum_iff_cycle_minimum f c y).mpr ?_⟩
  intro z hyz
  rw [hy]
  exact Nat.find_min' hex ⟨z, hxy.trans hyz, rfl⟩
theorem ac:0=0:=rfl
end
mutual
theorem minimum_unique {α : Type} [Finite α] (f : Perm α) (c : α → ℕ)
    (hc : Function.Injective c) {x y : α} (hx : IsMinimum f c x)
    (hy : IsMinimum f c y) (hxy : f.SameCycle x y) : x = y := by
  apply hc
  exact le_antisymm ((minimum_iff_cycle_minimum f c x).mp hx y hxy)
    ((minimum_iff_cycle_minimum f c y).mp hy x hxy.symm)
theorem ad:0=0:=rfl
end
noncomputable def minimumEquiv {α : Type} [Finite α] (f : Perm α) (c : α → ℕ)
    (hc : Function.Injective c) :
    {x : α // IsMinimum f c x} ≃ Quotient (Perm.SameCycle.setoid f) :=
  Equiv.ofBijective (fun x => Quotient.mk _ x.1) (by
    constructor
    · intro x y hxy
      apply Subtype.ext
      exact minimum_unique f c hc x.2 y.2 (Quotient.exact hxy)
    · intro q
      induction q using Quotient.inductionOn with
      | h x =>
        obtain ⟨y, hxy, hy⟩ := exists_minimum f c x
        exact ⟨⟨y, hy⟩, Quotient.sound hxy.symm⟩)
mutual
theorem minimum_ncard {α : Type} [Finite α] (f : Perm α) (c : α → ℕ)
    (hc : Function.Injective c) :
    Set.ncard {x : α | IsMinimum f c x} = Nat.card (Quot f.SameCycle) := by
  exact Nat.card_congr (minimumEquiv f c hc)
theorem ae:0=0:=rfl
end
abbrev HalfEdge (v j : ℕ) := Fin j × Fin (2 * v)
def code {v j : ℕ} (e : HalfEdge v j) : ℕ := e.1.val * (2 * v) + e.2.val
mutual
theorem code_injective (v j : ℕ) : Function.Injective (@code v j) := by
  intro x y h
  apply finProdFinEquiv.injective
  apply Fin.ext
  change x.2.val + (2 * v) * x.1.val = y.2.val + (2 * v) * y.1.val
  simpa only [code, Nat.add_comm, Nat.mul_comm] using h
theorem af:0=0:=rfl
end
def rotation (v j : ℕ) : Perm (HalfEdge v j) :=
  Equiv.prodCongr (Equiv.refl (Fin j)) (finRotate (2 * v))
def faceStep {v j : ℕ} (pair : Perm (HalfEdge v j)) (e : HalfEdge v j) : HalfEdge v j :=
  let (i, k) := pair e
  (i, ⟨(k.val + 1) % (2 * v), Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩)
mutual
theorem faceStep_eq {v j : ℕ} (pair : Perm (HalfEdge v j)) :
    faceStep pair = ((rotation v j * pair : Perm (HalfEdge v j)) : HalfEdge v j → HalfEdge v j) := by
  funext e
  apply Prod.ext
  · rfl
  · apply Fin.ext
    change ((pair e).2.val + 1) % (2 * v) = (finRotate (2 * v) (pair e).2).val
    have hr := congrArg Fin.val (finRotate_apply (pair e).2)
    simpa only [Fin.val_add, Fin.val_one', Nat.add_mod_mod] using hr.symm
theorem ag:0=0:=rfl
end
noncomputable def faces {v j : ℕ} (pair : Perm (HalfEdge v j)) : ℕ :=
  Set.ncard {e : HalfEdge v j | ∀ k : ℕ, code e ≤ code ((faceStep pair)^[k] e)}
mutual
theorem faces_eq_numCycles {v j : ℕ} (pair : Perm (HalfEdge v j)) :
    faces pair = Nat.card (Quot (rotation v j * pair).SameCycle) := by
  unfold faces
  rw [faceStep_eq]
  exact minimum_ncard _ _ (code_injective v j)
theorem ah:0=0:=rfl
end
mutual
theorem rotation_iterate (v j n : ℕ) (e : HalfEdge v j) :
    ((rotation v j : HalfEdge v j → HalfEdge v j)^[n]) e =
      (e.1, ((finRotate (2 * v) : Fin (2 * v) → Fin (2 * v))^[n]) e.2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    rfl
theorem ai:0=0:=rfl
end
mutual
theorem rotation_sameCycle {v j : ℕ} (e f : HalfEdge v j) :
    (rotation v j).SameCycle e f ↔ e.1 = f.1 := by
  rw [sameCycle_iff_iterate]
  constructor
  · rintro ⟨k, hk⟩
    rw [rotation_iterate] at hk
    have ht := congrArg (fun z : HalfEdge v j => z.1) hk
    exact ht
  · intro h
    letI : NeZero (2 * v) := e.2.neZero
    refine ⟨(f.2 - e.2).val, ?_⟩
    rw [rotation_iterate]
    apply Prod.ext
    · exact h
    · rw [← finCycle_eq_finRotate_iterate]
      simp only [finCycle_apply]
      abel
theorem aj:0=0:=rfl
end
noncomputable def rotationQuotient (v j : ℕ) (hv : 0 < v) :
    Quotient (Perm.SameCycle.setoid (rotation v j)) ≃ Fin j :=
  Equiv.ofBijective
    (Quotient.lift (fun e : HalfEdge v j => e.1)
      (fun e f h => (rotation_sameCycle e f).mp h)) (by
        constructor
        · intro x y h
          induction x using Quotient.inductionOn with
          | h e =>
            induction y using Quotient.inductionOn with
            | h f => exact Quotient.sound ((rotation_sameCycle e f).mpr h)
        · intro i
          exact ⟨Quotient.mk _ (i, ⟨0, by omega⟩), rfl⟩)
def vertexLink {v j : ℕ} (pair : Perm (HalfEdge v j)) (x y : Fin j) : Prop :=
  ∃ k : Fin (2 * v), (pair (x, k)).1 = y
def dartLink {v j : ℕ} (pair : Perm (HalfEdge v j))
    (e f : HalfEdge v j) : Prop := rotation v j e = f ∨ pair e = f
end U4MapFaces
namespace U4MapLiteralDictionary
open Equiv U4MapMatching U4MapComponents U4MapCanonicalBoundary U4MapConnectedRelabel
  U4MapGenusWeight U4MapRootCut
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
def EulerCondition (n : I → ℕ) (g E : ℕ) (M : Matching (Darts n)) : Prop :=
  Fintype.card I + (Nat.card (Quot (rotation n * toPerm M).SameCycle)+zeros n)+2*g=E+2
abbrev EulerMaps (n : I → ℕ) (g E : ℕ) :=
  {M : Matching (Darts n) // Connected Sigma.fst M ∧ EulerCondition n g E M}
mutual
theorem count_coefficient (n : I → ℕ) (g E : ℕ) (hc : Nat.card (Darts n)=2*E)
    (hj : Fintype.card I ≠ 0) :
    (count n).coeff (4*(g : ℤ)) = (Nat.card (EulerMaps n g E) : ℚ) := by
  classical
  let C := {M : Matching (Darts n) // Connected Sigma.fst M}
  let P : C → Prop := fun M => EulerCondition n g E M.val
  letI : Fintype C := Fintype.ofFinite _
  letI : Fintype {M : C // P M} := Fintype.ofFinite _
  letI : Fintype (EulerMaps n g E) := Fintype.ofFinite _
  let e : {M : C // P M} ≃ EulerMaps n g E :=
    { toFun := fun M => ⟨M.val.val,M.val.2,M.2⟩
      invFun := fun M => ⟨⟨M.val,M.2.1⟩,M.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he := Nat.card_congr e
  unfold count
  rw [if_neg hj,HahnSeries.coeff_sum]
  simp_rw [weight_coefficient _ _ _ _ g E hc]
  have hs : (∑ M : C, if P M then (1 : ℚ) else 0) = (Nat.card (EulerMaps n g E) : ℚ) := by
    rw [Finset.sum_boole,← Fintype.card_subtype P,← Nat.card_eq_fintype_card,he]
  convert hs using 1
  apply Finset.sum_congr rfl
  intro M hM
  simp only [P,EulerCondition]
  congr 1 <;> first | rfl | exact Subsingleton.elim _ _
theorem aa:0=0:=rfl
end
def uniformEquiv (v j : ℕ) : Darts (fun _ : Fin j => 2*v) ≃ U4MapFaces.HalfEdge v j where
  toFun x := (x.1,x.2)
  invFun x := ⟨x.1,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
abbrev uniform_rotation (v j : ℕ) (x : Darts (fun _ : Fin j => 2*v)) :
    uniformEquiv v j (rotation (fun _ : Fin j => 2*v) x) =
      U4MapFaces.rotation v j (uniformEquiv v j x) := rfl
mutual
theorem link_literal (v j : ℕ) (M : Matching (U4MapFaces.HalfEdge v j)) (a b : Fin j) :
    Link Prod.fst M a b ↔ U4MapFaces.vertexLink (toPerm M) a b := by
  constructor
  · rintro ⟨⟨i,k⟩,rfl,h⟩
    exact ⟨k,h⟩
  · rintro ⟨k,hk⟩
    exact ⟨(a,k),rfl,hk⟩
theorem ab:0=0:=rfl
end
mutual
theorem connected_literal (v j : ℕ) (M : Matching (U4MapFaces.HalfEdge v j)) :
    Connected Prod.fst M ↔ ∀ a b, Relation.EqvGen (U4MapFaces.vertexLink (toPerm M)) a b := by
  have h : Link Prod.fst M=U4MapFaces.vertexLink (toPerm M) := by
    funext a b
    exact propext (link_literal v j M a b)
  rw [Connected,h]
theorem ac:0=0:=rfl
end
mutual
theorem uniform_faces (v j : ℕ) (M : Matching (Darts (fun _ : Fin j => 2*v))) :
    Nat.card (Quot (rotation (fun _ : Fin j => 2*v)*toPerm M).SameCycle) =
      U4MapFaces.faces (toPerm (relabelMatching (uniformEquiv v j) M)) := by
  rw [U4MapFaces.faces_eq_numCycles]
  apply U4MapRelabel.numCycles_eq (uniformEquiv v j)
  intro x
  change uniformEquiv v j (rotation (fun _ : Fin j => 2*v) (M x)) =
    U4MapFaces.rotation v j (uniformEquiv v j (M ((uniformEquiv v j).symm (uniformEquiv v j x))))
  rw [Equiv.symm_apply_apply]
  exact uniform_rotation v j (M x)
theorem ad:0=0:=rfl
end
def literalCount (g v j : ℕ) : ℕ := Set.ncard {pair : Perm (U4MapFaces.HalfEdge v j) |
  Function.Involutive pair ∧ (∀ e, pair e ≠ e) ∧
    (∀ a b, Relation.EqvGen (U4MapFaces.vertexLink pair) a b) ∧
      j+U4MapFaces.faces pair+2*g=v*j+2}
def literalEquiv (g v j : ℕ) (hv : 0 < v) :
    EulerMaps (fun _ : Fin j => 2*v) g (v*j) ≃
      {pair : Perm (U4MapFaces.HalfEdge v j) |
        Function.Involutive pair ∧ (∀ e, pair e ≠ e) ∧
          (∀ a b, Relation.EqvGen (U4MapFaces.vertexLink pair) a b) ∧
            j+U4MapFaces.faces pair+2*g=v*j+2} := by
  classical
  have hz : zeros (fun _ : Fin j => 2*v)=0 := by
    simp [zeros,show 2*v ≠ 0 by omega]
  let e := uniformEquiv v j
  have he : ∀ M : Matching (Darts (fun _ : Fin j => 2*v)),
      (Connected Sigma.fst M ∧ EulerCondition (fun _ : Fin j => 2*v) g (v*j) M) ↔
      ((∀ a b, Relation.EqvGen (U4MapFaces.vertexLink (toPerm (relabelMatching e M))) a b) ∧
        j+U4MapFaces.faces (toPerm (relabelMatching e M))+2*g=v*j+2) := by
    intro M
    have hconn := connected_iff e (Equiv.refl (Fin j)) Sigma.fst Prod.fst (fun _ => rfl) M
    rw [connected_literal] at hconn
    have hf := uniform_faces v j M
    simp only [EulerCondition,Fintype.card_fin,hz,Nat.add_zero,hf]
    exact and_congr hconn Iff.rfl
  let E0 : EulerMaps (fun _ : Fin j => 2*v) g (v*j) ≃
      {M : Matching (U4MapFaces.HalfEdge v j) //
        (∀ a b, Relation.EqvGen (U4MapFaces.vertexLink (toPerm M)) a b) ∧
          j+U4MapFaces.faces (toPerm M)+2*g=v*j+2} :=
    Equiv.subtypeEquiv (matchingRelabelEquiv e) he
  let E1 : {M : Matching (U4MapFaces.HalfEdge v j) //
      ((∀ a b, Relation.EqvGen (U4MapFaces.vertexLink (toPerm M)) a b) ∧
        j+U4MapFaces.faces (toPerm M)+2*g=v*j+2)} ≃
      {p : {pair : Perm (U4MapFaces.HalfEdge v j) // Function.Involutive pair ∧ ∀ e, pair e ≠ e} //
        (∀ a b, Relation.EqvGen (U4MapFaces.vertexLink p.val) a b) ∧
          j+U4MapFaces.faces p.val+2*g=v*j+2} :=
    (permEquiv (α := U4MapFaces.HalfEdge v j)).subtypeEquiv (fun _ => Iff.rfl)
  let E2 : {p : {pair : Perm (U4MapFaces.HalfEdge v j) // Function.Involutive pair ∧ ∀ e, pair e ≠ e} //
      (∀ a b, Relation.EqvGen (U4MapFaces.vertexLink p.val) a b) ∧
        j+U4MapFaces.faces p.val+2*g=v*j+2} ≃
      {pair : Perm (U4MapFaces.HalfEdge v j) |
        Function.Involutive pair ∧ (∀ e, pair e ≠ e) ∧
          (∀ a b, Relation.EqvGen (U4MapFaces.vertexLink pair) a b) ∧
            j+U4MapFaces.faces pair+2*g=v*j+2} :=
    { toFun := fun p => ⟨p.val.val,p.val.2.1,p.val.2.2,p.2⟩
      invFun := fun p => ⟨⟨p.val,p.2.1,p.2.2.1⟩,p.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact E0.trans (E1.trans E2)
mutual
theorem literal_coefficient (g v j : ℕ) (hv : 0 < v) (hj : 0 < j) :
    (count (fun _ : Fin j => 2*v)).coeff (4*(g : ℤ)) = (literalCount g v j : ℚ) := by
  have hc : Nat.card (Darts (fun _ : Fin j => 2*v))=2*(v*j) := by
    rw [card_darts]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    ring
  rw [count_coefficient _ g (v*j) hc (by simpa using Nat.ne_of_gt hj)]
  congr 1
  exact Nat.card_congr (literalEquiv g v j hv)
theorem ae:0=0:=rfl
end
end
end U4MapLiteralDictionary
namespace U4MapMarkedBoundary
variable {R : Type} [CommSemiring R]
noncomputable section
mutual
theorem System.closed {q : R} {C : Boundary → R} (hC : System q C)
    (A : Subsemiring R) (hq : q ∈ A) : ∀ B, C B ∈ A := by
  classical
  have H : ∀ N B, total B=N → C B ∈ A := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro B htotal
      have low : ∀ T : Boundary, total T<N → C T ∈ A := by
        intro T hT
        exact ih (total T) hT T rfl
      by_cases hr0 : B.root=0
      · rw [hC.zero B hr0]
        split_ifs
        · exact A.one_mem
        · exact A.zero_mem
      · have hr : 0<B.root := Nat.pos_of_ne_zero hr0
        rw [hC.step B hr]
        apply A.add_mem
        · unfold mergeSource
          apply sum_mem
          intro i hi
          by_cases hm : B.degree i=0
          · simpa only [hm,Nat.cast_zero,zero_mul] using A.zero_mem
          · have ht := total_merge B i hr (Nat.pos_of_ne_zero hm)
            exact A.mul_mem (natCast_mem A _) (low _ (by omega))
        · unfold loopSource
          apply sum_mem
          intro a ha
          have ha' := Finset.mem_range.mp ha
          have ht := total_loop B a ha'
          apply A.add_mem (A.mul_mem hq (low _ (by omega)))
          apply sum_mem
          intro S hS
          have hs := total_partition B S a (B.root-a-2)
          have hb : a+(B.root-a-2)+2=B.root := by omega
          have hl : total (left B S a)<N := by dsimp only [total] at htotal; omega
          have hr : total (right B S (B.root-a-2))<N := by dsimp only [total] at htotal; omega
          exact A.mul_mem (low _ hl) (low _ hr)
  intro B
  exact H (total B) B rfl
theorem ai:0=0:=rfl
end
end
end U4MapMarkedBoundary
namespace U4MapCanonicalBoundary
open U4MapGenusSeries U4MapMarkedBoundary
noncomputable section
mutual
theorem actual_mem (B : Boundary) : actual B ∈ embed4.rangeS := by
  apply actualSystem.closed embed4.rangeS _ B
  exact ⟨PowerSeries.X,embed4_X⟩
theorem bt:0=0:=rfl
end
def actualPS (B : Boundary) : PowerSeries ℚ := ofMemRange (actual B) (actual_mem B)
abbrev embed_actualPS (B : Boundary) : embed4 (actualPS B)=actual B :=
  embed4_ofMemRange _ _
mutual
theorem actualPSSystem : U4MapMarkedBoundary.System (PowerSeries.X : PowerSeries ℚ) actualPS where
  zero B h := by
    apply embed4_injective
    rw [embed_actualPS,actualSystem.zero B h]
    split_ifs <;> simp only [map_one,map_zero]
  step B h := by
    apply embed4_injective
    rw [embed_actualPS,map_add,map_mergeSource,map_loopSource,embed4_X]
    simp only [embed_actualPS]
    exact actualSystem.step B h
theorem bu:0=0:=rfl
end
def uniformBoundary (v n : ℕ) : Boundary where
  Tail := Fin n
  finiteTail := inferInstance
  decEqTail := inferInstance
  root := 2*v
  degree _ := 2*v
mutual
theorem actualPS_uniform (g v n : ℕ) (hv : 0<v) :
    PowerSeries.coeff g (actualPS (uniformBoundary v n)) =
      (U4MapLiteralDictionary.literalCount g v (n+1) : ℚ) := by
  rw [← embed4_coeff,embed_actualPS]
  change (headCount (2*v) (fun _ : Fin n => 2*v)).coeff (4*(g : ℤ)) = _
  rw [← count_cons]
  have hd : consDegree (2*v) (fun _ : Fin n => 2*v) = (fun _ : Option (Fin n) => 2*v) := by
    funext i
    cases i <;> rfl
  rw [hd,count_reindex (finSuccEquiv' (0 : Fin (n+1))).symm (fun _ : Fin (n+1) => 2*v)]
  exact U4MapLiteralDictionary.literal_coefficient g v (n+1) hv (by omega)
theorem bv:0=0:=rfl
end
end
end U4MapCanonicalBoundary
namespace U4MapBinomial
def binNat (v k : ℕ) : ℕ :=
  if k ≤ v then Nat.choose (2 * v) (v - k) else 0
def bin (v k : ℕ) : ℚ := binNat v k
def central (d : ℕ) (x : ℚ) : ℚ :=
  ∏ i ∈ Finset.range d, (x ^ 2 - (i : ℚ) ^ 2)
def moment (d v : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (v + 1), 2 * (k : ℚ) * central d k * bin v k
mutual
theorem binNat_step (v k : ℕ) :
    (v + k + 1) * binNat v (k + 1) = (v - k) * binNat v k := by
  by_cases hk : k < v
  · have hk0 : k ≤ v := by omega
    have hk1 : k + 1 ≤ v := by omega
    have h1 : v - k - 1 + 1 = v - k := by omega
    have h2 : 2 * v - (v - k - 1) = v + k + 1 := by omega
    have h3 : v - (k + 1) = v - k - 1 := by omega
    have h := Nat.choose_succ_right_eq (2 * v) (v - k - 1)
    rw [h1, h2] at h
    simpa only [binNat, if_pos hk0, if_pos hk1, h3, Nat.mul_comm] using h.symm
  · have hk1 : ¬ k + 1 ≤ v := by omega
    have h0 : v - k = 0 := by omega
    simp [binNat, hk1, h0]
theorem aa:0=0:=rfl
end
mutual
theorem bin_step (v k : ℕ) :
    ((v : ℚ) + k + 1) * bin v (k + 1) = ((v : ℚ) - k) * bin v k := by
  by_cases hk : k ≤ v
  · have h := congrArg (fun n : ℕ => (n : ℚ)) (binNat_step v k)
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk, bin] using h
  · have hk1 : ¬ k + 1 ≤ v := by omega
    simp [bin, binNat, hk, hk1]
theorem ab:0=0:=rfl
end
@[simp] abbrev bin_after (v : ℕ) : bin v (v + 1) = 0 := by
  simp [bin, binNat]
@[simp] abbrev bin_zero (v : ℕ) : bin v 0 = Nat.choose (2 * v) v := by
  simp [bin, binNat]
@[simp] abbrev central_zero (x : ℚ) : central 0 x = 1 := by
  simp [central]
mutual
theorem central_succ (d : ℕ) (x : ℚ) :
    central (d + 1) x = central d x * (x ^ 2 - (d : ℚ) ^ 2) := by
  exact Finset.prod_range_succ (fun i : ℕ => x ^ 2 - (i : ℚ) ^ 2) d
theorem ac:0=0:=rfl
end
mutual
@[simp] theorem central_at_zero (d : ℕ) : central (d + 1) 0 = 0 := by
  induction d with
  | zero => simp [central_succ]
  | succ d ih => rw [central_succ, ih, zero_mul]
theorem ad:0=0:=rfl
end
mutual
theorem central_shift (d : ℕ) (x : ℚ) :
    central d (x + 1) * (x - d + 1) * x =
      central d x * (x + 1) * (x + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [central_succ, central_succ]
    push_cast
    linear_combination ((x - d) * (x + d + 1)) * ih
theorem ae:0=0:=rfl
end
def certificate (d v k : ℕ) : ℚ :=
  -((v : ℚ) + k) * ((k : ℚ) - d) * ((k : ℚ) - 1) * central d k * bin v k
mutual
theorem certificate_step (d v k : ℕ) :
    certificate d v (k + 1) - certificate d v k =
      2 * (k : ℚ) * central d k * bin v k *
        ((k : ℚ) ^ 2 - (d : ℚ) ^ 2 - ((d : ℚ) + 1) * ((v : ℚ) - d)) := by
  have hc := central_shift d (k : ℚ)
  have hb := bin_step v k
  dsimp only [certificate]
  push_cast
  linear_combination
    (-((v : ℚ) + k + 1) * bin v (k + 1)) * hc +
      (-((k : ℚ) + 1) * ((k : ℚ) + d) * central d k) * hb
theorem af:0=0:=rfl
end
mutual
@[simp] theorem certificate_zero (d v : ℕ) : certificate d v 0 = 0 := by
  cases d with
  | zero => simp [certificate]
  | succ d => simp [certificate]
theorem ag:0=0:=rfl
end
@[simp] abbrev certificate_after (d v : ℕ) : certificate d v (v + 1) = 0 := by
  simp [certificate]
mutual
theorem moment_succ (d v : ℕ) :
    moment (d + 1) v = ((d : ℚ) + 1) * ((v : ℚ) - d) * moment d v := by
  have hs := Finset.sum_range_sub (certificate d v) (v + 1)
  have heq : (∑ k ∈ Finset.range (v + 1),
      (certificate d v (k + 1) - certificate d v k)) =
      moment (d + 1) v - ((d : ℚ) + 1) * ((v : ℚ) - d) * moment d v := by
    rw [moment, moment, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [certificate_step, central_succ]
    ring
  rw [heq] at hs
  simpa only [certificate_after, certificate_zero, sub_self, sub_eq_zero] using hs
theorem ah:0=0:=rfl
end
def baseCertificate (v k : ℕ) : ℚ := ((v : ℚ) + k) * bin v k
mutual
theorem baseCertificate_step (v k : ℕ) :
    baseCertificate v k - baseCertificate v (k + 1) = 2 * (k : ℚ) * bin v k := by
  dsimp only [baseCertificate]
  push_cast
  linear_combination -(bin_step v k)
theorem ai:0=0:=rfl
end
mutual
theorem moment_zero (v : ℕ) :
    moment 0 v = (v : ℚ) * (Nat.choose (2 * v) v : ℚ) := by
  have hs := Finset.sum_range_sub' (baseCertificate v) (v + 1)
  have heq : (∑ k ∈ Finset.range (v + 1),
      (baseCertificate v k - baseCertificate v (k + 1))) = moment 0 v := by
    apply Finset.sum_congr rfl
    intro k hk
    simpa only [central_zero, mul_one] using baseCertificate_step v k
  rw [heq] at hs
  simpa [baseCertificate] using hs
theorem aj:0=0:=rfl
end
mutual
theorem moment_formula (d v : ℕ) :
    moment d v = (v : ℚ) * (Nat.choose (2 * v) v : ℚ) * (d.factorial : ℚ) *
      ∏ i ∈ Finset.range d, ((v : ℚ) - i) := by
  induction d with
  | zero => simpa using moment_zero v
  | succ d ih =>
    rw [moment_succ, ih, Nat.factorial_succ, Finset.prod_range_succ]
    push_cast
    ring
theorem ak:0=0:=rfl
end
open Polynomial
noncomputable section
def centralPoly (d : ℕ) : Polynomial ℚ :=
  ∏ i ∈ Finset.range d, (X - C ((i : ℚ) ^ 2))
def fallingPoly (d : ℕ) : Polynomial ℚ :=
  C (d.factorial : ℚ) * ∏ i ∈ Finset.range d, (X - C (i : ℚ))
mutual
theorem centralPoly_monic (d : ℕ) : (centralPoly d).Monic := by
  exact monic_prod_X_sub_C (fun i : ℕ => (i : ℚ) ^ 2) _
theorem al:0=0:=rfl
end
mutual
theorem centralPoly_natDegree (d : ℕ) : (centralPoly d).natDegree = d := by
  unfold centralPoly
  rw [natDegree_finsetProd_X_sub_C_eq_card]
  simp
theorem am:0=0:=rfl
end
mutual
theorem fallingPoly_natDegree (d : ℕ) : (fallingPoly d).natDegree = d := by
  rw [fallingPoly, natDegree_C_mul (by exact_mod_cast d.factorial_ne_zero)]
  rw [natDegree_finsetProd_X_sub_C_eq_card]
  simp
theorem an:0=0:=rfl
end
mutual
theorem centralPoly_eval (d : ℕ) (x : ℚ) :
    (centralPoly d).eval (x ^ 2) = central d x := by
  simp [centralPoly, central, eval_prod]
theorem ao:0=0:=rfl
end
mutual
theorem fallingPoly_eval (d : ℕ) (x : ℚ) :
    (fallingPoly d).eval x = (d.factorial : ℚ) *
      ∏ i ∈ Finset.range d, (x - i) := by
  simp [fallingPoly, eval_prod]
theorem ap:0=0:=rfl
end
def centralSeq : Polynomial.Sequence ℚ where
  elems' := centralPoly
  degree_eq' d := degree_eq_natDegree (centralPoly_monic d).ne_zero |>.trans
    (congrArg Nat.cast (centralPoly_natDegree d))
def fallingSeq : Polynomial.Sequence ℚ where
  elems' := fallingPoly
  degree_eq' d := degree_eq_natDegree (by
      apply mul_ne_zero
      · exact C_ne_zero.mpr (Nat.cast_ne_zero.mpr d.factorial_ne_zero)
      · exact (monic_prod_X_sub_C (fun i : ℕ => (i : ℚ)) _).ne_zero) |>.trans
    (congrArg Nat.cast (fallingPoly_natDegree d))
mutual
theorem sequence_leadingCoeff_unit (S : Polynomial.Sequence ℚ) (d : ℕ) :
    IsUnit (S d).leadingCoeff := by
  exact isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (S.ne_zero d))
theorem aq:0=0:=rfl
end
noncomputable def seqEquiv (S T : Polynomial.Sequence ℚ) :
    Polynomial ℚ ≃ₗ[ℚ] Polynomial ℚ :=
  (S.basis (sequence_leadingCoeff_unit S)).equiv
    (T.basis (sequence_leadingCoeff_unit T)) (Equiv.refl ℕ)
mutual
theorem seqEquiv_apply (S T : Polynomial.Sequence ℚ) (d : ℕ) :
    seqEquiv S T (S d) = T d := by
  simpa only [seqEquiv, Polynomial.Sequence.basis_eq_self, Equiv.refl_apply] using
    (Module.Basis.equiv_apply (S.basis (sequence_leadingCoeff_unit S)) d
      (T.basis (sequence_leadingCoeff_unit T)) (Equiv.refl ℕ))
theorem ar:0=0:=rfl
end
mutual
theorem seqEquiv_natDegree_le (S T : Polynomial.Sequence ℚ) (P : Polynomial ℚ) :
    (seqEquiv S T P).natDegree ≤ P.natDegree := by
  have hin : P ∈ Submodule.span ℚ (S '' Set.Iic P.natDegree) := by
    rw [S.span_degreeLE (fun i hi => sequence_leadingCoeff_unit S i)]
    exact (Polynomial.mem_degreeLE).mpr (degree_le_natDegree (p := P))
  have hsub : Submodule.span ℚ (S '' Set.Iic P.natDegree) ≤
      (Polynomial.degreeLE ℚ P.natDegree).comap (seqEquiv S T).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro p ⟨i, hi, rfl⟩
    change seqEquiv S T (S i) ∈ Polynomial.degreeLE ℚ P.natDegree
    rw [seqEquiv_apply, Polynomial.mem_degreeLE, T.degree_eq]
    exact_mod_cast hi
  exact natDegree_le_iff_degree_le.mpr (Polynomial.mem_degreeLE.mp (hsub hin))
theorem as:0=0:=rfl
end
mutual
theorem seqEquiv_natDegree (S T : Polynomial.Sequence ℚ) (P : Polynomial ℚ) :
    (seqEquiv S T P).natDegree = P.natDegree := by
  apply le_antisymm (seqEquiv_natDegree_le S T P)
  have h := seqEquiv_natDegree_le T S (seqEquiv S T P)
  have heq : seqEquiv T S = (seqEquiv S T).symm := by
    simp only [seqEquiv, Module.Basis.equiv_symm, Equiv.refl_symm]
  simpa only [heq, LinearEquiv.symm_apply_apply] using h
theorem au:0=0:=rfl
end
noncomputable def transform : Polynomial ℚ ≃ₗ[ℚ] Polynomial ℚ :=
  seqEquiv centralSeq fallingSeq
abbrev transform_natDegree (P : Polynomial ℚ) :
    (transform P).natDegree = P.natDegree := seqEquiv_natDegree _ _ _
abbrev transform_central (d : ℕ) : transform (centralPoly d) = fallingPoly d :=
  seqEquiv_apply centralSeq fallingSeq d
noncomputable def momentMap (v : ℕ) : Polynomial ℚ →ₗ[ℚ] ℚ :=
  ∑ k ∈ Finset.range (v + 1),
    (2 * (k : ℚ) * bin v k) • (Polynomial.aeval ((k : ℚ) ^ 2)).toLinearMap
mutual
theorem momentMap_apply (v : ℕ) (P : Polynomial ℚ) :
    momentMap v P = ∑ k ∈ Finset.range (v + 1),
      2 * (k : ℚ) * P.eval ((k : ℚ) ^ 2) * bin v k := by
  simp [momentMap, mul_assoc, mul_left_comm, mul_comm]
theorem av:0=0:=rfl
end
noncomputable def outputMap (v : ℕ) : Polynomial ℚ →ₗ[ℚ] ℚ :=
  ((v : ℚ) * (Nat.choose (2 * v) v : ℚ)) • (Polynomial.aeval (v : ℚ)).toLinearMap
mutual
theorem outputMap_apply (v : ℕ) (P : Polynomial ℚ) :
    outputMap v P = (v : ℚ) * (Nat.choose (2 * v) v : ℚ) * P.eval (v : ℚ) := by
  simp [outputMap]
theorem ax:0=0:=rfl
end
mutual
theorem momentMap_eq (v : ℕ) :
    momentMap v = (outputMap v).comp transform.toLinearMap := by
  apply (centralSeq.basis (sequence_leadingCoeff_unit centralSeq)).ext
  intro d
  simp only [Polynomial.Sequence.basis_eq_self, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  change momentMap v (centralPoly d) = outputMap v (transform (centralPoly d))
  rw [transform_central, outputMap_apply, momentMap_apply, fallingPoly_eval]
  simp only [centralPoly_eval]
  simpa only [moment, mul_assoc] using moment_formula d v
theorem ay:0=0:=rfl
end
mutual
theorem transformed_sum (P : Polynomial ℚ) (v : ℕ) :
    (∑ k ∈ Finset.range (v + 1),
      2 * (k : ℚ) * P.eval ((k : ℚ) ^ 2) * bin v k) =
      (v : ℚ) * (Nat.choose (2 * v) v : ℚ) * (transform P).eval (v : ℚ) := by
  rw [← momentMap_apply, momentMap_eq]
  exact outputMap_apply v (transform P)
theorem ba:0=0:=rfl
end
mutual
theorem fallingPoly_leadingCoeff (d : ℕ) :
    (fallingPoly d).leadingCoeff = (d.factorial : ℚ) := by
  rw [fallingPoly, leadingCoeff_mul, leadingCoeff_C,
    (monic_prod_X_sub_C (fun i : ℕ => (i : ℚ)) _).leadingCoeff, mul_one]
theorem bb:0=0:=rfl
end
mutual
theorem transform_degree (P : Polynomial ℚ) : (transform P).degree = P.degree := by
  by_cases hp : P = 0
  · simp [hp]
  · have ht : transform P ≠ 0 := by
      intro h
      exact hp (transform.injective (by simpa only [map_zero] using h))
    rw [degree_eq_natDegree ht, degree_eq_natDegree hp, transform_natDegree]
theorem bc:0=0:=rfl
end
mutual
theorem transform_leadingCoeff (P : Polynomial ℚ) :
    (transform P).leadingCoeff = P.leadingCoeff * (P.natDegree.factorial : ℚ) := by
  by_cases hp : P = 0
  · simp [hp]
  have hc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hmon : (centralPoly P.natDegree).Monic := centralPoly_monic _
  have hdeg : P.degree = (P.leadingCoeff • centralPoly P.natDegree).degree := by
    rw [smul_eq_C_mul, degree_C_mul hc, degree_eq_natDegree hmon.ne_zero,
      centralPoly_natDegree, degree_eq_natDegree hp]
  have hlead : P.leadingCoeff = (P.leadingCoeff • centralPoly P.natDegree).leadingCoeff := by
    rw [smul_eq_C_mul, leadingCoeff_mul, leadingCoeff_C, hmon.leadingCoeff, mul_one]
  have hlow := P.degree_sub_lt_left hdeg hp hlead
  have hzero : (transform (P - P.leadingCoeff • centralPoly P.natDegree)).coeff
      P.natDegree = 0 := by
    apply coeff_eq_zero_of_degree_lt
    rw [transform_degree]
    simpa only [degree_eq_natDegree hp] using hlow
  have hf : (fallingPoly P.natDegree).coeff P.natDegree = (P.natDegree.factorial : ℚ) := by
    conv_lhs => arg 2; rw [← fallingPoly_natDegree P.natDegree]
    rw [coeff_natDegree, fallingPoly_leadingCoeff]
  rw [map_sub, map_smul, transform_central, coeff_sub, coeff_smul, hf, smul_eq_mul] at hzero
  have ht : (transform P).coeff P.natDegree = (transform P).leadingCoeff := by
    rw [← transform_natDegree P, coeff_natDegree]
  rw [ht, sub_eq_zero] at hzero
  exact hzero
theorem bd:0=0:=rfl
end
end
end U4MapBinomial
namespace U4MapMultiAlgebra
open Polynomial U4MapBinomial
noncomputable section
def q (d : ℕ) : Polynomial ℚ := transform ((X : Polynomial ℚ) ^ d)
abbrev q_degree (d : ℕ) : (q d).natDegree = d := by simp [q, transform_natDegree]
mutual
theorem q_leading (d : ℕ) : (q d).leadingCoeff = (d.factorial : ℚ) := by
  rw [q, transform_leadingCoeff]
  simp
theorem aa:0=0:=rfl
end
mutual
theorem q_ne_zero (d : ℕ) : q d ≠ 0 := by
  rw [← leadingCoeff_ne_zero, q_leading]
  exact_mod_cast Nat.factorial_ne_zero d
theorem ab:0=0:=rfl
end
def mono {j : ℕ} (m : Fin j → ℕ) : Polynomial ℚ := ∏ i, q (m i)
def deg {j : ℕ} (m : Fin j → ℕ) : ℕ := ∑ i, m i
def fac {j : ℕ} (m : Fin j → ℕ) : ℚ := ∏ i, ((m i).factorial : ℚ)
mutual
theorem mono_degree {j : ℕ} (m : Fin j → ℕ) : (mono m).natDegree = deg m := by
  rw [mono, natDegree_prod _ _ (fun i _ => q_ne_zero (m i))]
  simp only [q_degree, deg]
theorem ac:0=0:=rfl
end
mutual
theorem mono_leading {j : ℕ} (m : Fin j → ℕ) : (mono m).leadingCoeff = fac m := by
  simp only [mono, leadingCoeff_prod, q_leading, fac]
theorem ad:0=0:=rfl
end
mutual
theorem fac_pos {j : ℕ} (m : Fin j → ℕ) : 0 < fac m := by
  unfold fac
  apply Finset.prod_pos
  intro i hi
  exact_mod_cast Nat.factorial_pos (m i)
theorem ae:0=0:=rfl
end
def diagonal {j : ℕ} (a : (Fin j → ℕ) →₀ ℚ) : Polynomial ℚ :=
  ∑ m ∈ a.support, C (a m) * mono m
mutual
theorem diagonal_degree_le {j D : ℕ} (a : (Fin j → ℕ) →₀ ℚ)
    (hdeg : ∀ m ∈ a.support, deg m ≤ D) : (diagonal a).natDegree ≤ D := by
  unfold diagonal
  apply natDegree_sum_le_of_forall_le
  intro m hm
  calc
    (C (a m) * mono m).natDegree ≤ (C (a m)).natDegree + (mono m).natDegree := natDegree_mul_le
    _ = deg m := by simp only [natDegree_C, mono_degree, zero_add]
    _ ≤ D := hdeg m hm
theorem af:0=0:=rfl
end
mutual
theorem diagonal_coeff_top {j D : ℕ} (a : (Fin j → ℕ) →₀ ℚ)
    (hdeg : ∀ m ∈ a.support, deg m ≤ D) :
    (diagonal a).coeff D = ∑ m ∈ a.support, if deg m = D then a m * fac m else 0 := by
  unfold diagonal
  rw [finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro m hm
  rw [coeff_C_mul]
  by_cases he : deg m = D
  · rw [if_pos he, ← he, ← mono_degree m, coeff_natDegree, mono_leading]
  · rw [if_neg he, coeff_eq_zero_of_natDegree_lt, mul_zero]
    rw [mono_degree]
    exact lt_of_le_of_ne (hdeg m hm) he
theorem ag:0=0:=rfl
end
mutual
theorem diagonal_coeff_top_pos {j D : ℕ} (a : (Fin j → ℕ) →₀ ℚ)
    (hdeg : ∀ m ∈ a.support, deg m ≤ D)
    (hnonneg : ∀ m ∈ a.support, deg m = D → 0 ≤ a m)
    (hsome : ∃ m ∈ a.support, deg m = D ∧ 0 < a m) :
    0 < (diagonal a).coeff D := by
  rw [diagonal_coeff_top a hdeg]
  apply Finset.sum_pos'
  · intro m hm
    by_cases hd : deg m = D
    · rw [if_pos hd]
      exact mul_nonneg (hnonneg m hm hd) (fac_pos m).le
    · rw [if_neg hd]
  · obtain ⟨m, hm, hd, ha⟩ := hsome
    exact ⟨m, hm, by rw [if_pos hd]; exact mul_pos ha (fac_pos m)⟩
theorem ah:0=0:=rfl
end
abbrev diagonal_degree {j D : ℕ} (a : (Fin j → ℕ) →₀ ℚ)
    (hdeg : ∀ m ∈ a.support, deg m ≤ D)
    (hnonneg : ∀ m ∈ a.support, deg m = D → 0 ≤ a m)
    (hsome : ∃ m ∈ a.support, deg m = D ∧ 0 < a m) :
    (diagonal a).natDegree = D :=
  natDegree_eq_of_le_of_coeff_ne_zero (diagonal_degree_le a hdeg)
    (ne_of_gt (diagonal_coeff_top_pos a hdeg hnonneg hsome))
def weight (v : ℕ) (k : Fin (v + 1)) : ℚ := 2 * (k.val : ℚ) * bin v k.val
def base (v : ℕ) : ℚ := (v : ℚ) * (Nat.choose (2 * v) v : ℚ)
mutual
theorem q_moment (d v : ℕ) :
    (∑ k : Fin (v + 1), weight v k * ((k.val : ℚ) ^ 2) ^ d) =
      base v * (q d).eval (v : ℚ) := by
  have h := transformed_sum ((X : Polynomial ℚ) ^ d) v
  simp only [eval_pow, eval_X] at h
  rw [← Fin.sum_univ_eq_sum_range] at h
  simpa only [weight, base, q, mul_assoc, mul_left_comm, mul_comm] using h
theorem ai:0=0:=rfl
end
mutual
theorem mono_moment {j : ℕ} (m : Fin j → ℕ) (v : ℕ) :
    (∑ k : Fin j → Fin (v + 1), ∏ i, weight v (k i) * (((k i).val : ℚ) ^ 2) ^ m i) =
      base v ^ j * (mono m).eval (v : ℚ) := by
  rw [← Fintype.prod_sum (fun (i : Fin j) (k : Fin (v + 1)) =>
    weight v k * ((k.val : ℚ) ^ 2) ^ m i)]
  simp_rw [q_moment]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [mono, eval_prod]
theorem aj:0=0:=rfl
end
def inputEval {j : ℕ} (a : (Fin j → ℕ) →₀ ℚ) (x : Fin j → ℚ) : ℚ :=
  ∑ m ∈ a.support, a m * ∏ i, (x i ^ 2) ^ m i
mutual
theorem family_moment {j : ℕ} (a : (Fin j → ℕ) →₀ ℚ) (v : ℕ) :
    (∑ k : Fin j → Fin (v + 1), (∏ i, weight v (k i)) *
      inputEval a (fun i => ((k i).val : ℚ))) =
      base v ^ j * (diagonal a).eval (v : ℚ) := by
  simp_rw [inputEval, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [diagonal, eval_finsetSum, Finset.mul_sum]
  simp only [eval_mul, eval_C]
  apply Finset.sum_congr rfl
  intro m hm
  calc
    (∑ k : Fin j → Fin (v + 1), (∏ i, weight v (k i)) *
        (a m * ∏ i, (((k i).val : ℚ) ^ 2) ^ m i)) =
      a m * ∑ k : Fin j → Fin (v + 1),
        ∏ i, weight v (k i) * (((k i).val : ℚ) ^ 2) ^ m i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.prod_mul_distrib]
      ring
    _ = a m * (base v ^ j * (mono m).eval (v : ℚ)) := by rw [mono_moment]
    _ = base v ^ j * (a m * (mono m).eval (v : ℚ)) := by ring
theorem ak:0=0:=rfl
end
def finalPoly {j : ℕ} (a : (Fin j → ℕ) →₀ ℚ) : Polynomial ℚ :=
  (X * (X + 1)) ^ j * diagonal a
mutual
theorem finalPoly_degree {j D : ℕ} (a : (Fin j → ℕ) →₀ ℚ)
    (hdeg : ∀ m ∈ a.support, deg m ≤ D)
    (hnonneg : ∀ m ∈ a.support, deg m = D → 0 ≤ a m)
    (hsome : ∃ m ∈ a.support, deg m = D ∧ 0 < a m) :
    (finalPoly a).natDegree = 2 * j + D := by
  have hdiag : diagonal a ≠ 0 := by
    intro hz
    have h := diagonal_coeff_top_pos a hdeg hnonneg hsome
    rw [hz, coeff_zero] at h
    exact lt_irrefl _ h
  have hb : ((X : Polynomial ℚ) * (X + 1)).natDegree = 2 := by compute_degree <;> norm_num
  have hb0 : ((X : Polynomial ℚ) * (X + 1)) ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at hb
    norm_num at hb
  rw [finalPoly, natDegree_mul (pow_ne_zero _ hb0) hdiag,
    natDegree_pow, hb, diagonal_degree a hdeg hnonneg hsome]
  omega
theorem al:0=0:=rfl
end
mutual
theorem base_catalan (v : ℕ) : base v = (catalan v : ℚ) * ((v : ℚ) * (v + 1)) := by
  have hc := congrArg (fun n : ℕ => (n : ℚ)) (succ_mul_catalan_eq_centralBinom v)
  push_cast at hc
  change (v : ℚ) * (Nat.centralBinom v : ℚ) = _
  rw [← hc]
  ring
theorem am:0=0:=rfl
end
mutual
theorem family_catalan {j : ℕ} (a : (Fin j → ℕ) →₀ ℚ) (v : ℕ) :
    (∑ k : Fin j → Fin (v + 1), (∏ i, weight v (k i)) *
      inputEval a (fun i => ((k i).val : ℚ))) =
      (catalan v : ℚ) ^ j * (finalPoly a).eval (v : ℚ) := by
  rw [family_moment, base_catalan, mul_pow]
  simp only [finalPoly, eval_mul, eval_pow, eval_add, eval_X, eval_one]
  ring
theorem an:0=0:=rfl
end
end
end U4MapMultiAlgebra
namespace U4MapPolynomialTerms
abbrev Terms (I : Type) := List (ℚ × I)
structure TopBound {I : Type} (deg : I → ℕ) (D : ℕ) (L : Terms I) : Prop where
  bound : ∀ t ∈ L, deg t.2 ≤ D
  nonneg : ∀ t ∈ L, deg t.2 = D → 0 ≤ t.1
structure Good {I : Type} (deg : I → ℕ) (D : ℕ) (L : Terms I) : Prop extends TopBound deg D L where
  positive : ∃ t ∈ L, deg t.2 = D ∧ 0 < t.1
noncomputable section
variable {I J K : Type}
def eval (L : Terms I) (f : I → ℚ) : ℚ := (L.map (fun t => t.1 * f t.2)).sum
def bind (L : Terms I) (C : I → Terms J) : Terms J :=
  L.flatMap (fun t => (C t.2).map (fun s => (t.1 * s.1,s.2)))
def tensor (L : Terms I) (M : Terms J) : Terms (I × J) :=
  L.flatMap (fun t => M.map (fun s => (t.1 * s.1,(t.2,s.2))))
def rename (f : I → J) (L : Terms I) : Terms J := L.map (fun t => (t.1,f t.2))
mutual
theorem eval_append (L M : Terms I) (f : I → ℚ) : eval (L ++ M) f = eval L f + eval M f := by
  simp only [eval,List.map_append,List.sum_append]
theorem aa:0=0:=rfl
end
mutual
theorem eval_scale (c : ℚ) (L : Terms I) (f : I → ℚ) :
    eval (L.map (fun t => (c * t.1,t.2))) f = c * eval L f := by
  induction L with
  | nil => simp [eval]
  | cons t L ih =>
    change c * t.1 * f t.2 + eval (L.map (fun t => (c * t.1,t.2))) f =
      c * (t.1 * f t.2 + eval L f)
    rw [ih]
    ring
theorem ab:0=0:=rfl
end
mutual
theorem eval_bind (L : Terms I) (C : I → Terms J) (f : J → ℚ) :
    eval (bind L C) f = eval L (fun i => eval (C i) f) := by
  induction L with
  | nil => simp [eval,bind]
  | cons t L ih =>
    change eval (((C t.2).map (fun s => (t.1 * s.1,s.2))) ++ bind L C) f =
      t.1 * eval (C t.2) f + eval L (fun i => eval (C i) f)
    rw [eval_append,eval_scale,ih]
theorem ac:0=0:=rfl
end
abbrev TopBound.nil (d : I → ℕ) (D : ℕ) : TopBound d D ([] : Terms I) := by
  constructor <;> simp
mutual
theorem TopBound.append {d : I → ℕ} {D : ℕ} {L M : Terms I}
    (hL : TopBound d D L) (hM : TopBound d D M) : TopBound d D (L ++ M) where
  bound t ht := by
    rcases List.mem_append.mp ht with h | h
    · exact hL.bound t h
    · exact hM.bound t h
  nonneg t ht hd := by
    rcases List.mem_append.mp ht with h | h
    · exact hL.nonneg t h hd
    · exact hM.nonneg t h hd
theorem ad:0=0:=rfl
end
mutual
theorem Good.append_left {d : I → ℕ} {D : ℕ} {L M : Terms I}
    (hL : Good d D L) (hM : TopBound d D M) : Good d D (L ++ M) where
  toTopBound := hL.toTopBound.append hM
  positive := by
    obtain ⟨t,ht,hd,hp⟩ := hL.positive
    exact ⟨t,List.mem_append_left M ht,hd,hp⟩
theorem ae:0=0:=rfl
end
mutual
theorem TopBound.bind {d : I → ℕ} {e : J → ℕ} {D s : ℕ} {L : Terms I}
    {C : I → Terms J} (hL : TopBound d D L)
    (hC : ∀ i, TopBound e (d i + s) (C i)) : TopBound e (D + s) (bind L C) where
  bound u hu := by
    obtain ⟨t,ht,hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    have h1 := hL.bound t ht
    have h2 := (hC t.2).bound v hv
    dsimp only at *
    omega
  nonneg u hu hd := by
    obtain ⟨t,ht,hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    change e v.2 = D + s at hd
    have h1 := hL.bound t ht
    have h2 := (hC t.2).bound v hv
    have heq : d t.2 = D := by omega
    have hveq : e v.2 = d t.2 + s := by simpa only [heq] using hd
    exact mul_nonneg (hL.nonneg t ht heq) ((hC t.2).nonneg v hv hveq)
theorem af:0=0:=rfl
end
mutual
theorem Good.bind {d : I → ℕ} {e : J → ℕ} {D s : ℕ} {L : Terms I}
    {C : I → Terms J} (hL : Good d D L)
    (hC : ∀ i, Good e (d i + s) (C i)) : Good e (D + s) (bind L C) where
  toTopBound := hL.toTopBound.bind (fun i => (hC i).toTopBound)
  positive := by
    obtain ⟨t,ht,hd,hp⟩ := hL.positive
    obtain ⟨v,hv,hvd,hvp⟩ := (hC t.2).positive
    refine ⟨(t.1 * v.1,v.2),List.mem_flatMap.mpr ⟨t,ht,?_⟩,?_,mul_pos hp hvp⟩
    · exact List.mem_map.mpr ⟨v,hv,rfl⟩
    · simpa only [hd] using hvd
theorem ag:0=0:=rfl
end
mutual
theorem TopBound.tensor {d : I → ℕ} {e : J → ℕ} {D E : ℕ} {L : Terms I} {M : Terms J}
    (hL : TopBound d D L) (hM : TopBound e E M) :
    TopBound (fun p : I × J => d p.1 + e p.2) (D + E) (tensor L M) where
  bound u hu := by
    obtain ⟨t,ht,hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    exact Nat.add_le_add (hL.bound t ht) (hM.bound v hv)
  nonneg u hu hd := by
    obtain ⟨t,ht,hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    change d t.2 + e v.2 = D + E at hd
    have h1 := hL.bound t ht
    have h2 := hM.bound v hv
    have hd1 : d t.2 = D := by omega
    have hd2 : e v.2 = E := by omega
    exact mul_nonneg (hL.nonneg t ht hd1) (hM.nonneg v hv hd2)
theorem ah:0=0:=rfl
end
mutual
theorem Good.tensor {d : I → ℕ} {e : J → ℕ} {D E : ℕ} {L : Terms I} {M : Terms J}
    (hL : Good d D L) (hM : Good e E M) :
    Good (fun p : I × J => d p.1 + e p.2) (D + E) (tensor L M) where
  toTopBound := hL.toTopBound.tensor hM.toTopBound
  positive := by
    obtain ⟨t,ht,hd,hp⟩ := hL.positive
    obtain ⟨v,hv,hvd,hvp⟩ := hM.positive
    refine ⟨(t.1 * v.1,(t.2,v.2)),List.mem_flatMap.mpr ⟨t,ht,?_⟩,?_,mul_pos hp hvp⟩
    · exact List.mem_map.mpr ⟨v,hv,rfl⟩
    · simp only [hd,hvd]
theorem ai:0=0:=rfl
end
mutual
theorem TopBound.rename {d : I → ℕ} {e : J → ℕ} {D : ℕ} {L : Terms I}
    (hL : TopBound d D L) (f : I → J) (hf : ∀ i, e (f i) = d i) :
    TopBound e D (rename f L) where
  bound t ht := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    simpa only [hf] using hL.bound u hu
  nonneg t ht hd := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    exact hL.nonneg u hu (by simpa only [hf] using hd)
theorem aj:0=0:=rfl
end
mutual
theorem Good.rename {d : I → ℕ} {e : J → ℕ} {D : ℕ} {L : Terms I}
    (hL : Good d D L) (f : I → J) (hf : ∀ i, e (f i) = d i) :
    Good e D (rename f L) where
  toTopBound := hL.toTopBound.rename f hf
  positive := by
    obtain ⟨t,ht,hd,hp⟩ := hL.positive
    exact ⟨(t.1,f t.2),List.mem_map.mpr ⟨t,ht,rfl⟩,(hf t.2).trans hd,hp⟩
theorem ak:0=0:=rfl
end
end
end U4MapPolynomialTerms
namespace U4MapPolynomialTerms
open Polynomial
noncomputable section
mutual
theorem range_sum {R : Type} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]
theorem al:0=0:=rfl
end
def ofPolynomial (P : ℚ[X]) : Terms ℕ :=
  (List.range (P.natDegree + 1)).map (fun n => (P.coeff n,n))
mutual
theorem ofPolynomial_bound (P : ℚ[X]) (hp : 0 ≤ P.leadingCoeff) :
    TopBound id P.natDegree (ofPolynomial P) where
  bound t ht := by
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp ht
    have hn' := List.mem_range.mp hn
    exact Nat.le_of_lt_succ hn'
  nonneg t ht hd := by
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp ht
    change n = P.natDegree at hd
    subst n
    simpa only [Polynomial.coeff_natDegree] using hp
theorem am:0=0:=rfl
end
mutual
theorem ofPolynomial_good (P : ℚ[X]) (hp : 0 < P.leadingCoeff) :
    Good id P.natDegree (ofPolynomial P) where
  toTopBound := ofPolynomial_bound P hp.le
  positive := by
    refine ⟨(P.leadingCoeff,P.natDegree),?_,rfl,hp⟩
    apply List.mem_map.mpr
    exact ⟨P.natDegree,List.mem_range.mpr (Nat.lt_succ_self _),by rw [Polynomial.coeff_natDegree]⟩
theorem an:0=0:=rfl
end
mutual
theorem eval_ofPolynomial (P : ℚ[X]) (x : ℚ) :
    eval (ofPolynomial P) (fun n => x ^ n) = P.eval x := by
  simp only [eval,ofPolynomial,List.map_map,Function.comp_def]
  rw [range_sum,Polynomial.eval_eq_sum_range]
theorem ao:0=0:=rfl
end
mutual
theorem eval_factor {I : Type} (L : Terms I) (c : ℚ) (f : I → ℚ) :
    eval L (fun i => c * f i) = c * eval L f := by
  induction L with
  | nil => simp [eval]
  | cons t L ih =>
    change t.1 * (c * f t.2) + eval L (fun i => c * f i) = c * (t.1 * f t.2 + eval L f)
    rw [ih]
    ring
theorem ap:0=0:=rfl
end
mutual
theorem sum_eval {I A : Type} [Fintype A] (L : Terms I) (w : A → ℚ) (f : A → I → ℚ) :
    (∑ x, w x * eval L (f x)) = eval L (fun i => ∑ x, w x * f x i) := by
  induction L with
  | nil => simp [eval]
  | cons t L ih =>
    simp only [eval,List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib] at *
    rw [ih]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    ring
theorem aq:0=0:=rfl
end
end
end U4MapPolynomialTerms
namespace U4MapTermsDiagonal
open Polynomial U4MapPolynomialTerms U4MapMultiAlgebra
noncomputable section
abbrev Exponents (j : ℕ) := Fin j → ℕ
def diagonal {j : ℕ} (L : Terms (Exponents j)) : ℚ[X] :=
  (L.map (fun t => C t.1 * mono t.2)).sum
def finalPoly {j : ℕ} (L : Terms (Exponents j)) : ℚ[X] :=
  (X * (X + 1)) ^ j * diagonal L
mutual
theorem diagonal_degree_le {j D : ℕ} (L : Terms (Exponents j))
    (h : ∀ t ∈ L, deg t.2 ≤ D) : (diagonal L).natDegree ≤ D := by
  induction L with
  | nil => simp [diagonal]
  | cons t L ih =>
    have ht := h t (List.mem_cons_self)
    have hl : ∀ s ∈ L, deg s.2 ≤ D := fun s hs => h s (List.mem_cons_of_mem _ hs)
    have ha : (C t.1 * mono t.2).natDegree ≤ D := by
      calc
        _ ≤ (C t.1).natDegree + (mono t.2).natDegree := natDegree_mul_le
        _ = deg t.2 := by simp only [natDegree_C,mono_degree,zero_add]
        _ ≤ D := ht
    change (C t.1 * mono t.2 + diagonal L).natDegree ≤ D
    exact (Polynomial.natDegree_add_le _ _).trans (max_le ha (ih hl))
theorem aa:0=0:=rfl
end
mutual
theorem diagonal_coeff_top {j D : ℕ} (L : Terms (Exponents j))
    (h : ∀ t ∈ L, deg t.2 ≤ D) :
    (diagonal L).coeff D =
      (L.map (fun t => if deg t.2 = D then t.1 * fac t.2 else 0)).sum := by
  induction L with
  | nil => simp [diagonal]
  | cons t L ih =>
    have ht := h t (List.mem_cons_self)
    have hl : ∀ s ∈ L, deg s.2 ≤ D := fun s hs => h s (List.mem_cons_of_mem _ hs)
    change (C t.1 * mono t.2 + diagonal L).coeff D = _
    rw [Polynomial.coeff_add,ih hl]
    simp only [List.map_cons,List.sum_cons]
    congr 1
    rw [Polynomial.coeff_C_mul]
    by_cases hd : deg t.2 = D
    · rw [if_pos hd,← hd,← mono_degree,Polynomial.coeff_natDegree,mono_leading]
    · rw [if_neg hd,Polynomial.coeff_eq_zero_of_natDegree_lt, mul_zero]
      rw [mono_degree]
      omega
theorem ab:0=0:=rfl
end
mutual
theorem diagonal_top_pos {j D : ℕ} (L : Terms (Exponents j)) (h : Good deg D L) :
    0 < (diagonal L).coeff D := by
  rw [diagonal_coeff_top L h.bound]
  let f := fun t : ℚ × Exponents j => if deg t.2 = D then t.1 * fac t.2 else 0
  have hn : ∀ x ∈ L.map f, (0 : ℚ) ≤ x := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    dsimp only [f]
    split_ifs with hd
    · exact mul_nonneg (h.nonneg t ht hd) (fac_pos _).le
    · exact le_rfl
  obtain ⟨t,ht,hd,hp⟩ := h.positive
  have hf : 0 < f t := by
    dsimp only [f]
    rw [if_pos hd]
    exact mul_pos hp (fac_pos _)
  exact hf.trans_le (List.single_le_sum hn _ (List.mem_map.mpr ⟨t,ht,rfl⟩))
theorem ac:0=0:=rfl
end
abbrev diagonal_degree {j D : ℕ} (L : Terms (Exponents j)) (h : Good deg D L) :
    (diagonal L).natDegree = D :=
  natDegree_eq_of_le_of_coeff_ne_zero (diagonal_degree_le L h.bound)
    (ne_of_gt (diagonal_top_pos L h))
mutual
theorem finalPoly_degree {j D : ℕ} (L : Terms (Exponents j)) (h : Good deg D L) :
    (finalPoly L).natDegree = 2 * j + D := by
  have hd0 : diagonal L ≠ 0 := by
    intro hz
    have hp := diagonal_top_pos L h
    rw [hz,Polynomial.coeff_zero] at hp
    exact lt_irrefl _ hp
  have hb : ((X : ℚ[X]) * (X + 1)).natDegree = 2 := by compute_degree <;> norm_num
  have hb0 : ((X : ℚ[X]) * (X + 1)) ≠ 0 := by
    intro hz
    rw [hz,natDegree_zero] at hb
    norm_num at hb
  rw [finalPoly,natDegree_mul (pow_ne_zero _ hb0) hd0,natDegree_pow,hb,diagonal_degree L h]
  omega
theorem ad:0=0:=rfl
end
mutual
theorem diagonal_eval {j : ℕ} (L : Terms (Exponents j)) (x : ℚ) :
    (diagonal L).eval x = U4MapPolynomialTerms.eval L (fun m => (mono m).eval x) := by
  induction L with
  | nil => simp [diagonal,U4MapPolynomialTerms.eval]
  | cons t L ih =>
    change (C t.1 * mono t.2 + diagonal L).eval x = t.1 * (mono t.2).eval x + _
    rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,ih]
    rfl
theorem ae:0=0:=rfl
end
def inputEval {j : ℕ} (L : Terms (Exponents j)) (x : Fin j → ℚ) : ℚ :=
  U4MapPolynomialTerms.eval L (fun m => ∏ i, (x i ^ 2) ^ m i)
mutual
theorem family_moment {j : ℕ} (L : Terms (Exponents j)) (v : ℕ) :
    (∑ k : Fin j → Fin (v + 1), (∏ i, weight v (k i)) *
      inputEval L (fun i => ((k i).val : ℚ))) =
      base v ^ j * (diagonal L).eval (v : ℚ) := by
  unfold inputEval
  rw [sum_eval]
  have h : (fun m : Exponents j => ∑ k : Fin j → Fin (v + 1),
      (∏ i, weight v (k i)) * ∏ i, (((k i).val : ℚ) ^ 2) ^ m i) =
      (fun m => base v ^ j * (mono m).eval (v : ℚ)) := by
    funext m
    simpa only [← Finset.prod_mul_distrib] using mono_moment m v
  rw [h,eval_factor,diagonal_eval]
theorem af:0=0:=rfl
end
mutual
theorem family_catalan {j : ℕ} (L : Terms (Exponents j)) (v : ℕ) :
    (∑ k : Fin j → Fin (v + 1), (∏ i, weight v (k i)) *
      inputEval L (fun i => ((k i).val : ℚ))) =
      (catalan v : ℚ) ^ j * (finalPoly L).eval (v : ℚ) := by
  rw [family_moment,base_catalan,mul_pow]
  simp only [finalPoly,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_one]
  ring
theorem ag:0=0:=rfl
end
end
end U4MapTermsDiagonal
namespace U4MapOddSeries
open PowerSeries
abbrev PS := PowerSeries ℚ
noncomputable section
def J : PS := PowerSeries.mk (fun n => if n % 2 = 0 then 1 else 0)
def H : PS := (1 + X ^ 2) * J
def E : Derivation ℚ PS PS := (X : PS) • PowerSeries.derivative ℚ
mutual
theorem coeff_E (f : PS) (n : ℕ) : coeff n (E f) = (n : ℚ) * coeff n f := by
  cases n with
  | zero => simp [E, Derivation.smul_apply, smul_eq_mul]
  | succ n => simp [E, Derivation.smul_apply, smul_eq_mul, PowerSeries.coeff_derivative]; ring
theorem aa:0=0:=rfl
end
mutual
theorem E_mul (f g : PS) : E (f * g) = E f * g + f * E g := by
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  ring
theorem ab:0=0:=rfl
end
abbrev E_C (c : ℚ) : E (C c) = 0 := by simp [E, Derivation.smul_apply, smul_eq_mul]
abbrev E_X : E (X : PS) = X := by simp [E, Derivation.smul_apply, smul_eq_mul]
mutual
theorem E_X_pow (n : ℕ) : E ((X : PS) ^ n) = (n : PS) * X ^ n := by
  apply PowerSeries.ext
  intro k
  rw [coeff_E]
  have hc : (n : PS) = C (n : ℚ) := by simp
  rw [hc, PowerSeries.coeff_C_mul]
  by_cases h : n = k
  · subst k
    simp
  · simp [PowerSeries.coeff_X_pow, h, Ne.symm h]
theorem ac:0=0:=rfl
end
mutual
theorem J_unit : (1 - (X : PS) ^ 2) * J = 1 := by
  apply PowerSeries.ext
  intro n
  rw [sub_mul, one_mul, map_sub]
  cases n with
  | zero => simp [J]
  | succ n =>
    cases n with
    | zero => simp [J, PowerSeries.coeff_X_pow_mul']
    | succ n =>
      have hn : n + 1 + 1 - 2 = n := by omega
      have he : (n + 1 + 1) % 2 = n % 2 := by omega
      rw [PowerSeries.coeff_X_pow_mul', if_pos (by omega), hn]
      simp [J, he]
theorem ad:0=0:=rfl
end
mutual
theorem J_derivative : PowerSeries.derivative ℚ J = 2 * X * J ^ 2 := by
  have hJ : J = (1 - (X : PS) ^ 2)⁻¹ :=
    (PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr (by simpa only [mul_comm] using J_unit)
  rw [hJ, PowerSeries.derivative_inv']
  simp only [map_sub, PowerSeries.derivative_one, PowerSeries.derivative_pow,
    PowerSeries.derivative_X, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  ring
theorem ae:0=0:=rfl
end
mutual
theorem E_J : E J = 2 * X ^ 2 * J ^ 2 := by
  rw [E, Derivation.smul_apply, smul_eq_mul, J_derivative]
  ring
theorem af:0=0:=rfl
end
mutual
theorem H_square : H ^ 2 = 1 + 4 * X ^ 2 * J ^ 2 := by
  have h := congrArg (fun f : PS => f ^ 2) J_unit
  unfold H
  linear_combination h
theorem ag:0=0:=rfl
end
mutual
theorem E_H : E H = 4 * X ^ 2 * J ^ 2 := by
  rw [H, E_mul, map_add, Derivation.map_one_eq_zero, E_X_pow, E_J]
  simp only [zero_add]
  linear_combination -2 * X ^ 2 * J * J_unit
theorem ah:0=0:=rfl
end
def A : PS := X * J
def u (r : ℕ) : PS := A ^ r
def v (r : ℕ) : PS := u r * H
abbrev E_A : E A = A * H := by
  rw [A, E_mul, E_X, E_J]
  unfold H
  linear_combination -X * J * J_unit
mutual
theorem E_u_mul (r : ℕ) : E (u r) = (r : PS) * u r * H := by
  induction r with
  | zero => simp [u]
  | succ r ih =>
    have hu : u (r + 1) = u r * A := by simp only [u, pow_succ]
    rw [hu, E_mul, ih, E_A]
    push_cast
    ring
theorem ai:0=0:=rfl
end
mutual
theorem E_u (r : ℕ) : E (u r) = (r : ℚ) • v r := by
  rw [E_u_mul, v, PowerSeries.smul_eq_C_mul]
  simp only [map_natCast]
  ring
theorem aj:0=0:=rfl
end
abbrev u_shift (r : ℕ) : u (r + 2) = X ^ 2 * J ^ 2 * u r := by
  simp only [u, A, pow_add, pow_two]
  ring
mutual
theorem u_second (r : ℕ) :
    E (E (u r)) - ((r : ℚ) ^ 2) • u r =
      (4 * (r : ℚ) * (r + 1)) • u (r + 2) := by
  rw [E_u_mul, E_mul, E_mul, Derivation.map_natCast, E_u_mul, E_H]
  simp only [zero_mul, zero_add, PowerSeries.smul_eq_C_mul, map_mul,
    map_pow, map_add, map_natCast, map_one]
  rw [u_shift]
  have hc : (C (4 : ℚ) : PS) = 4 := by
    rw [show (4 : ℚ) = 1 + 1 + 1 + 1 by norm_num, map_add, map_add, map_add, map_one]
    ring
  rw [hc]
  linear_combination (r : PS) ^ 2 * u r * H_square
theorem ak:0=0:=rfl
end
abbrev E_smul (c : ℚ) (f : PS) : E (c • f) = c • E f :=
  E.toLinearMap.map_smul c f
mutual
theorem v_second (r : ℕ) (hr : 0 < r) :
    E (E (v r)) - ((r : ℚ) ^ 2) • v r =
      (4 * ((r : ℚ) + 1) * (r + 2)) • v (r + 2) := by
  have h := congrArg (fun f : PS => E f) (u_second r)
  simp only [map_sub, E_smul, E_u, smul_smul] at h
  have hrq : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  apply (smul_right_injective (M := PS) hrq)
  change (r : ℚ) • (E (E (v r)) - ((r : ℚ) ^ 2) • v r) =
    (r : ℚ) • ((4 * ((r : ℚ) + 1) * (r + 2)) • v (r + 2))
  rw [smul_sub, smul_smul, smul_smul]
  convert h using 1 <;> module
theorem al:0=0:=rfl
end
end
end U4MapOddSeries
namespace U4MapOddSeries
open PowerSeries U4MapOddCentral
noncomputable section
def evenSeries (a : ℕ) : PS := PowerSeries.mk
  (fun n => if n % 2 = 0 then B a n else 0)
def oddSeries (a : ℕ) : PS := PowerSeries.mk
  (fun n => if n % 2 = 1 then D a n else 0)
mutual
theorem evenSeries_step (a : ℕ) :
    evenSeries (a + 1) = E (E (evenSeries a)) - ((2 * (a + 1) : ℚ) ^ 2) • evenSeries a := by
  apply PowerSeries.ext
  intro n
  rw [map_sub, coeff_E, coeff_E, PowerSeries.coeff_smul]
  simp only [evenSeries, PowerSeries.coeff_mk, smul_eq_mul]
  by_cases he : n % 2 = 0
  · simp only [if_pos he, B_succ]
    ring
  · simp [he]
theorem am:0=0:=rfl
end
mutual
theorem oddSeries_step (a : ℕ) :
    oddSeries (a + 1) = E (E (oddSeries a)) - ((2 * a + 1 : ℚ) ^ 2) • oddSeries a := by
  apply PowerSeries.ext
  intro n
  rw [map_sub, coeff_E, coeff_E, PowerSeries.coeff_smul]
  simp only [oddSeries, PowerSeries.coeff_mk, smul_eq_mul]
  by_cases he : n % 2 = 1
  · simp only [if_pos he, D_succ]
    ring
  · simp [he]
theorem an:0=0:=rfl
end
mutual
theorem evenSeries_zero : evenSeries 0 = (2 : ℚ) • u 2 := by
  have h : evenSeries 0 = E J := by
    apply PowerSeries.ext
    intro n
    rw [coeff_E]
    simp only [evenSeries, PowerSeries.coeff_mk, B, evenFactor, Finset.range_zero,
      Finset.prod_empty, Polynomial.eval_one, mul_one, J]
    by_cases he : n % 2 = 0 <;> simp [he]
  rw [h, E_J, PowerSeries.smul_eq_C_mul]
  have h2 : (C (2 : ℚ) : PS) = 2 := by
    rw [show (2 : ℚ) = 1 + 1 by norm_num, map_add, map_one]
    ring
  rw [h2]
  simp only [u, A, pow_two]
  ring
theorem ao:0=0:=rfl
end
mutual
theorem coeff_A (n : ℕ) : coeff n A = if n % 2 = 1 then 1 else 0 := by
  cases n with
  | zero => simp [A]
  | succ n =>
    rw [A, PowerSeries.coeff_succ_X_mul]
    simp only [J, PowerSeries.coeff_mk]
    have he : (n + 1) % 2 = 1 ↔ n % 2 = 0 := by omega
    simp only [he]
theorem ap:0=0:=rfl
end
mutual
theorem oddSeries_zero : oddSeries 0 = v 1 := by
  have h : oddSeries 0 = E A := by
    apply PowerSeries.ext
    intro n
    rw [coeff_E, coeff_A]
    simp only [oddSeries, PowerSeries.coeff_mk, D, oddFactor, Finset.range_zero,
      Finset.prod_empty, Polynomial.eval_one, mul_one]
    by_cases he : n % 2 = 1 <;> simp [he]
  rw [h, E_A]
  simp only [v, u, pow_one]
theorem aq:0=0:=rfl
end
def evenWeight (a : ℕ) : ℚ := 2 ^ (2 * a + 1) * (Nat.factorial (2 * a + 1) : ℚ)
def oddWeight (a : ℕ) : ℚ := 2 ^ (2 * a) * (Nat.factorial (2 * a + 1) : ℚ)
abbrev evenWeight_zero : evenWeight 0 = 2 := by norm_num [evenWeight]
abbrev oddWeight_zero : oddWeight 0 = 1 := by norm_num [oddWeight]
abbrev evenWeight_pos (a : ℕ) : 0 < evenWeight a := by
  unfold evenWeight
  positivity
abbrev oddWeight_pos (a : ℕ) : 0 < oddWeight a := by
  unfold oddWeight
  positivity
mutual
theorem fact_two_step (n : ℕ) : (Nat.factorial (n + 2) : ℚ) =
    ((n : ℚ) + 2) * (n + 1) * (Nat.factorial n : ℚ) := by
  rw [show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  ring
theorem ar:0=0:=rfl
end
mutual
theorem evenWeight_step (a : ℕ) : evenWeight (a + 1) =
    evenWeight a * (4 * (2 * a + 2 : ℚ) * (2 * a + 3)) := by
  unfold evenWeight
  rw [show 2 * (a + 1) + 1 = (2 * a + 1) + 2 by omega, pow_add, fact_two_step]
  push_cast
  ring
theorem as:0=0:=rfl
end
mutual
theorem oddWeight_step (a : ℕ) : oddWeight (a + 1) =
    oddWeight a * (4 * (2 * a + 2 : ℚ) * (2 * a + 3)) := by
  unfold oddWeight
  simp only [Nat.mul_add, Nat.mul_one]
  rw [show 2 * a + 2 + 1 = (2 * a + 1) + 2 by omega, pow_add, fact_two_step]
  push_cast
  ring
theorem au:0=0:=rfl
end
mutual
theorem evenSeries_closed (a : ℕ) : evenSeries a = evenWeight a • u (2 * a + 2) := by
  induction a with
  | zero => simpa only [Nat.mul_zero, Nat.zero_add, evenWeight_zero] using evenSeries_zero
  | succ a ih =>
    rw [evenSeries_step, ih, E_smul, E_smul]
    calc
      _ = evenWeight a • (E (E (u (2 * a + 2))) -
          ((2 * a + 2 : ℚ) ^ 2) • u (2 * a + 2)) := by module
      _ = evenWeight a • ((4 * (2 * a + 2 : ℚ) * (2 * a + 3)) • u (2 * a + 4)) := by
        have hu := u_second (2 * a + 2)
        rw [show 2 * a + 2 + 2 = 2 * a + 4 by omega] at hu
        convert congrArg (fun f : PS => evenWeight a • f) hu using 1 <;> push_cast <;> module
      _ = _ := by
        rw [smul_smul, evenWeight_step]
        congr 1 <;> omega
theorem av:0=0:=rfl
end
mutual
theorem oddSeries_closed (a : ℕ) : oddSeries a = oddWeight a • v (2 * a + 1) := by
  induction a with
  | zero => simpa only [Nat.mul_zero, Nat.zero_add, oddWeight_zero, one_smul] using oddSeries_zero
  | succ a ih =>
    rw [oddSeries_step, ih, E_smul, E_smul]
    calc
      _ = oddWeight a • (E (E (v (2 * a + 1))) -
          ((2 * a + 1 : ℚ) ^ 2) • v (2 * a + 1)) := by module
      _ = oddWeight a • ((4 * (2 * a + 2 : ℚ) * (2 * a + 3)) • v (2 * a + 3)) := by
        have hv := v_second (2 * a + 1) (by omega)
        rw [show 2 * a + 1 + 2 = 2 * a + 3 by omega] at hv
        convert congrArg (fun f : PS => oddWeight a • f) hv using 1 <;> push_cast <;> module
      _ = _ := by
        rw [smul_smul, oddWeight_step]
        congr 1 <;> omega
theorem ax:0=0:=rfl
end
end
end U4MapOddSeries
namespace U4MapOddSeries
open PowerSeries U4MapOddCentral Polynomial
noncomputable section
abbrev u_product (r s t : ℕ) : u r * u s * u t = u (r + s + t) := by
  simp only [u, pow_add]
abbrev uv_product (r s t : ℕ) : u r * v s * u t = v (r + s + t) := by
  simp only [u, v, pow_add]
  ring
mutual
theorem vv_product (r s t : ℕ) :
    v r * v s * u t = u (r + s + t) + 4 * u (r + s + t + 2) := by
  calc
    _ = u (r + s + t) * H ^ 2 := by simp only [u, v, pow_add]; ring
    _ = _ := by rw [H_square, u_shift]; ring
theorem ay:0=0:=rfl
end
mutual
theorem smul_product (a b c : ℚ) (f g h : PS) :
    (a • f) * (b • g) * (c • h) = (a * b * c) • (f * g * h) := by
  simp only [PowerSeries.smul_eq_C_mul, map_mul]
  ring
theorem ba:0=0:=rfl
end
def eeCoeff (a b : ℕ) : ℚ := evenWeight a * evenWeight b * 2 / evenWeight (a + b + 2)
def eoCoeff (a b : ℕ) : ℚ := evenWeight a * oddWeight b * 2 / oddWeight (a + b + 2)
def ooLowCoeff (a b : ℕ) : ℚ := oddWeight a * oddWeight b * 2 / evenWeight (a + b + 1)
def ooHighCoeff (a b : ℕ) : ℚ := oddWeight a * oddWeight b * 8 / evenWeight (a + b + 2)
mutual
theorem eeCoeff_pos (a b : ℕ) : 0 < eeCoeff a b := by
  unfold eeCoeff
  exact div_pos (mul_pos (mul_pos (evenWeight_pos a) (evenWeight_pos b)) (by norm_num))
    (evenWeight_pos _)
theorem bb:0=0:=rfl
end
mutual
theorem eoCoeff_pos (a b : ℕ) : 0 < eoCoeff a b := by
  unfold eoCoeff
  exact div_pos (mul_pos (mul_pos (evenWeight_pos a) (oddWeight_pos b)) (by norm_num))
    (oddWeight_pos _)
theorem bc:0=0:=rfl
end
mutual
theorem ooLowCoeff_pos (a b : ℕ) : 0 < ooLowCoeff a b := by
  unfold ooLowCoeff
  exact div_pos (mul_pos (mul_pos (oddWeight_pos a) (oddWeight_pos b)) (by norm_num))
    (evenWeight_pos _)
theorem bd:0=0:=rfl
end
mutual
theorem ooHighCoeff_pos (a b : ℕ) : 0 < ooHighCoeff a b := by
  unfold ooHighCoeff
  exact div_pos (mul_pos (mul_pos (oddWeight_pos a) (oddWeight_pos b)) (by norm_num))
    (evenWeight_pos _)
theorem be:0=0:=rfl
end
mutual
theorem eeSeries (a b : ℕ) : evenSeries a * evenSeries b * evenSeries 0 =
    eeCoeff a b • evenSeries (a + b + 2) := by
  rw [evenSeries_closed, evenSeries_closed, evenSeries_closed, evenSeries_closed,
    evenWeight_zero, smul_product, u_product, smul_smul]
  rw [show (2 * a + 2) + (2 * b + 2) + 2 = 2 * (a + b + 2) + 2 by omega]
  congr 1
  unfold eeCoeff
  rw [div_mul_cancel₀ _ (ne_of_gt (evenWeight_pos _))]
theorem bf:0=0:=rfl
end
mutual
theorem eoSeries (a b : ℕ) : evenSeries a * oddSeries b * evenSeries 0 =
    eoCoeff a b • oddSeries (a + b + 2) := by
  rw [evenSeries_closed, oddSeries_closed, evenSeries_closed, oddSeries_closed,
    evenWeight_zero, smul_product, uv_product, smul_smul]
  rw [show (2 * a + 2) + (2 * b + 1) + 2 = 2 * (a + b + 2) + 1 by omega]
  congr 1
  unfold eoCoeff
  rw [div_mul_cancel₀ _ (ne_of_gt (oddWeight_pos _))]
theorem bg:0=0:=rfl
end
mutual
theorem ooSeries (a b : ℕ) : oddSeries a * oddSeries b * evenSeries 0 =
    ooLowCoeff a b • evenSeries (a + b + 1) +
      ooHighCoeff a b • evenSeries (a + b + 2) := by
  rw [oddSeries_closed, oddSeries_closed, evenSeries_closed,
    evenSeries_closed, evenSeries_closed, evenWeight_zero, smul_product,
    vv_product, smul_smul, smul_smul]
  rw [show (2 * a + 1) + (2 * b + 1) + 2 = 2 * (a + b + 1) + 2 by omega,
    show 2 * (a + b + 1) + 2 + 2 = 2 * (a + b + 2) + 2 by omega]
  have hl : ooLowCoeff a b * evenWeight (a + b + 1) = oddWeight a * oddWeight b * 2 := by
    unfold ooLowCoeff
    exact div_mul_cancel₀ _ (ne_of_gt (evenWeight_pos _))
  have hh : ooHighCoeff a b * evenWeight (a + b + 2) = oddWeight a * oddWeight b * 8 := by
    unfold ooHighCoeff
    exact div_mul_cancel₀ _ (ne_of_gt (evenWeight_pos _))
  rw [hl, hh]
  have hc : (4 : PS) = PowerSeries.C (4 : ℚ) := by
    rw [show (4 : ℚ) = 1 + 1 + 1 + 1 by norm_num, map_add, map_add, map_add, map_one]
    ring
  rw [hc, ← PowerSeries.smul_eq_C_mul]
  module
theorem bh:0=0:=rfl
end
def eePoly (a b : ℕ) : ℚ[X] := Polynomial.C (eeCoeff a b) * evenFactor (a + b + 2)
def eoPoly (a b : ℕ) : ℚ[X] := Polynomial.C (eoCoeff a b) * oddFactor (a + b + 2)
def ooPoly (a b : ℕ) : ℚ[X] := Polynomial.C (ooLowCoeff a b) * evenFactor (a + b + 1) +
  Polynomial.C (ooHighCoeff a b) * evenFactor (a + b + 2)
mutual
theorem coeff_eeSeries (a b n : ℕ) :
    PowerSeries.coeff n (evenSeries a * evenSeries b * evenSeries 0) =
      if n % 2 = 0 then (n : ℚ) * (eePoly a b).eval ((n : ℚ) ^ 2) else 0 := by
  rw [eeSeries, PowerSeries.coeff_smul]
  simp only [evenSeries, PowerSeries.coeff_mk, smul_eq_mul, eePoly,
    Polynomial.eval_mul, Polynomial.eval_C, B]
  by_cases he : n % 2 = 0 <;> simp [he] <;> ring
theorem bi:0=0:=rfl
end
mutual
theorem coeff_eoSeries (a b n : ℕ) :
    PowerSeries.coeff n (evenSeries a * oddSeries b * evenSeries 0) =
      if n % 2 = 1 then (n : ℚ) * (eoPoly a b).eval ((n : ℚ) ^ 2) else 0 := by
  rw [eoSeries, PowerSeries.coeff_smul]
  simp only [oddSeries, PowerSeries.coeff_mk, smul_eq_mul, eoPoly,
    Polynomial.eval_mul, Polynomial.eval_C, D]
  by_cases he : n % 2 = 1 <;> simp [he] <;> ring
theorem bj:0=0:=rfl
end
mutual
theorem coeff_ooSeries (a b n : ℕ) :
    PowerSeries.coeff n (oddSeries a * oddSeries b * evenSeries 0) =
      if n % 2 = 0 then (n : ℚ) * (ooPoly a b).eval ((n : ℚ) ^ 2) else 0 := by
  rw [ooSeries, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul]
  simp only [evenSeries, PowerSeries.coeff_mk, smul_eq_mul, ooPoly,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, B]
  by_cases he : n % 2 = 0 <;> simp [he] <;> ring
theorem bk:0=0:=rfl
end
abbrev oddFactor_monic (a : ℕ) : (oddFactor a).Monic :=
  Polynomial.monic_prod_X_sub_C (fun i : ℕ => (2 * i + 1 : ℚ) ^ 2) _
mutual
theorem oddFactor_natDegree (a : ℕ) : (oddFactor a).natDegree = a := by
  unfold oddFactor
  rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
  simp
theorem bl:0=0:=rfl
end
mutual
theorem eePoly_degree (a b : ℕ) : (eePoly a b).natDegree = a + b + 2 := by
  rw [eePoly, Polynomial.natDegree_C_mul (ne_of_gt (eeCoeff_pos a b)), evenFactor_natDegree]
theorem bm:0=0:=rfl
end
mutual
theorem eoPoly_degree (a b : ℕ) : (eoPoly a b).natDegree = a + b + 2 := by
  rw [eoPoly, Polynomial.natDegree_C_mul (ne_of_gt (eoCoeff_pos a b)), oddFactor_natDegree]
theorem bn:0=0:=rfl
end
mutual
theorem ooPoly_degree (a b : ℕ) : (ooPoly a b).natDegree = a + b + 2 := by
  have hl : (Polynomial.C (ooLowCoeff a b) * evenFactor (a + b + 1)).natDegree = a + b + 1 := by
    rw [Polynomial.natDegree_C_mul (ne_of_gt (ooLowCoeff_pos a b)), evenFactor_natDegree]
  have hh : (Polynomial.C (ooHighCoeff a b) * evenFactor (a + b + 2)).natDegree = a + b + 2 := by
    rw [Polynomial.natDegree_C_mul (ne_of_gt (ooHighCoeff_pos a b)), evenFactor_natDegree]
  rw [ooPoly, Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega), hh]
theorem bo:0=0:=rfl
end
mutual
theorem eePoly_leadingCoeff (a b : ℕ) : (eePoly a b).leadingCoeff = eeCoeff a b := by
  rw [eePoly, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    (evenFactor_monic _).leadingCoeff, mul_one]
theorem bp:0=0:=rfl
end
mutual
theorem eoPoly_leadingCoeff (a b : ℕ) : (eoPoly a b).leadingCoeff = eoCoeff a b := by
  rw [eoPoly, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    (oddFactor_monic _).leadingCoeff, mul_one]
theorem bq:0=0:=rfl
end
mutual
theorem ooPoly_leadingCoeff (a b : ℕ) : (ooPoly a b).leadingCoeff = ooHighCoeff a b := by
  have hl : (Polynomial.C (ooLowCoeff a b) * evenFactor (a + b + 1)).natDegree = a + b + 1 := by
    rw [Polynomial.natDegree_C_mul (ne_of_gt (ooLowCoeff_pos a b)), evenFactor_natDegree]
  have hh : (Polynomial.C (ooHighCoeff a b) * evenFactor (a + b + 2)).natDegree = a + b + 2 := by
    rw [Polynomial.natDegree_C_mul (ne_of_gt (ooHighCoeff_pos a b)), evenFactor_natDegree]
  rw [ooPoly, Polynomial.leadingCoeff_add_of_degree_lt
    (Polynomial.degree_lt_degree (by omega)), Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C, (evenFactor_monic _).leadingCoeff, mul_one]
theorem br:0=0:=rfl
end
end
end U4MapOddSeries
namespace U4MapOddSeries
open Polynomial U4MapOddCentral
noncomputable section
def parityFactor (e : Bool) (a : ℕ) : ℚ[X] := if e then oddFactor a else evenFactor a
mutual
theorem parityFactor_monic (e : Bool) (a : ℕ) : (parityFactor e a).Monic := by
  cases e
  · exact evenFactor_monic a
  · exact oddFactor_monic a
theorem bt:0=0:=rfl
end
mutual
theorem parityFactor_degree (e : Bool) (a : ℕ) : (parityFactor e a).natDegree = a := by
  cases e
  · exact evenFactor_natDegree a
  · exact oddFactor_natDegree a
theorem bu:0=0:=rfl
end
def paritySeq (e : Bool) : Polynomial.Sequence ℚ where
  elems' := parityFactor e
  degree_eq' a := (degree_eq_natDegree (parityFactor_monic e a).ne_zero).trans
    (congrArg Nat.cast (parityFactor_degree e a))
abbrev paritySeq_unit (e : Bool) (a : ℕ) : IsUnit (paritySeq e a).leadingCoeff :=
  isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr ((paritySeq e).ne_zero a))
def parityBasis (e : Bool) : Module.Basis ℕ ℚ ℚ[X] := (paritySeq e).basis (paritySeq_unit e)
abbrev parityBasis_apply (e : Bool) (a : ℕ) : parityBasis e a = parityFactor e a :=
  Polynomial.Sequence.basis_eq_self _ _ a
def basisPoly (e f : Bool) (a b : ℕ) : ℚ[X] :=
  if e then (if f then ooPoly a b else eoPoly b a) else (if f then eoPoly a b else eePoly a b)
mutual
theorem basisPoly_degree (e f : Bool) (a b : ℕ) : (basisPoly e f a b).natDegree = a + b + 2 := by
  cases e <;> cases f <;> simp only [basisPoly,Bool.false_eq_true,ite_false,ite_true]
  · exact eePoly_degree a b
  · exact eoPoly_degree a b
  · simpa only [Nat.add_comm] using eoPoly_degree b a
  · exact ooPoly_degree a b
theorem bv:0=0:=rfl
end
mutual
theorem basisPoly_lc_pos (e f : Bool) (a b : ℕ) : 0 < (basisPoly e f a b).leadingCoeff := by
  cases e <;> cases f <;> simp only [basisPoly,Bool.false_eq_true,ite_false,ite_true]
  · rw [eePoly_leadingCoeff]; exact eeCoeff_pos _ _
  · rw [eoPoly_leadingCoeff]; exact eoCoeff_pos _ _
  · rw [eoPoly_leadingCoeff]; exact eoCoeff_pos _ _
  · rw [ooPoly_leadingCoeff]; exact ooHighCoeff_pos _ _
theorem bw:0=0:=rfl
end
def tripleMap (e f : Bool) : ℚ[X] →ₗ[ℚ] (ℚ[X] →ₗ[ℚ] ℚ[X]) :=
  (parityBasis e).constr ℚ (fun a => (parityBasis f).constr ℚ (basisPoly e f a))
mutual
theorem tripleMap_basis (e f : Bool) (a b : ℕ) :
    tripleMap e f (parityFactor e a) (parityFactor f b) = basisPoly e f a b := by
  rw [← parityBasis_apply e a,← parityBasis_apply f b]
  simp only [tripleMap,Module.Basis.constr_basis]
theorem bx:0=0:=rfl
end
mutual
theorem triple_fixed_degreeLE (e f : Bool) (a : ℕ) (Q : ℚ[X]) (n : ℕ) (hq : Q.degree ≤ n) :
    (tripleMap e f (parityFactor e a) Q).degree ≤ a + n + 2 := by
  have hin : Q ∈ Submodule.span ℚ (paritySeq f '' Set.Iic n) := by
    rw [(paritySeq f).span_degreeLE (fun i hi => paritySeq_unit f i)]
    exact Polynomial.mem_degreeLE.mpr hq
  have hs : Submodule.span ℚ (paritySeq f '' Set.Iic n) ≤
      (Polynomial.degreeLE ℚ (a + n + 2)).comap (tripleMap e f (parityFactor e a)) := by
    apply Submodule.span_le.mpr
    rintro p ⟨b,hb,rfl⟩
    change b ≤ n at hb
    change tripleMap e f (parityFactor e a) (parityFactor f b) ∈ Polynomial.degreeLE ℚ (a+n+2)
    rw [tripleMap_basis,Polynomial.mem_degreeLE,
      degree_eq_natDegree (leadingCoeff_ne_zero.mp (ne_of_gt (basisPoly_lc_pos e f a b))),basisPoly_degree]
    exact_mod_cast (show a + b + 2 ≤ a + n + 2 by omega)
  exact Polynomial.mem_degreeLE.mp (hs hin)
theorem bz:0=0:=rfl
end
mutual
theorem triple_fixed_degreeLT (e f : Bool) (a : ℕ) (Q : ℚ[X]) (n : ℕ) (hq : Q.degree < n) :
    (tripleMap e f (parityFactor e a) Q).degree < a + n + 2 := by
  have hin : Q ∈ Submodule.span ℚ (paritySeq f '' Set.Iio n) := by
    rw [(paritySeq f).span_degreeLT (fun i hi => paritySeq_unit f i)]
    exact Polynomial.mem_degreeLT.mpr hq
  have hs : Submodule.span ℚ (paritySeq f '' Set.Iio n) ≤
      (Polynomial.degreeLT ℚ (a + n + 2)).comap (tripleMap e f (parityFactor e a)) := by
    apply Submodule.span_le.mpr
    rintro p ⟨b,hb,rfl⟩
    change b < n at hb
    change tripleMap e f (parityFactor e a) (parityFactor f b) ∈ Polynomial.degreeLT ℚ (a+n+2)
    rw [tripleMap_basis,Polynomial.mem_degreeLT,
      degree_eq_natDegree (leadingCoeff_ne_zero.mp (ne_of_gt (basisPoly_lc_pos e f a b))),basisPoly_degree]
    exact_mod_cast (show a + b + 2 < a + n + 2 by omega)
  exact Polynomial.mem_degreeLT.mp (hs hin)
theorem ca:0=0:=rfl
end
mutual
theorem triple_degreeLE (e f : Bool) (P Q : ℚ[X]) (m n : ℕ)
    (hp : P.degree ≤ m) (hq : Q.degree ≤ n) :
    (tripleMap e f P Q).degree ≤ m + n + 2 := by
  have hin : P ∈ Submodule.span ℚ (paritySeq e '' Set.Iic m) := by
    rw [(paritySeq e).span_degreeLE (fun i hi => paritySeq_unit e i)]
    exact Polynomial.mem_degreeLE.mpr hp
  have hs : Submodule.span ℚ (paritySeq e '' Set.Iic m) ≤
      (Polynomial.degreeLE ℚ (m + n + 2)).comap ((tripleMap e f).flip Q) := by
    apply Submodule.span_le.mpr
    rintro p ⟨a,ha,rfl⟩
    change a ≤ m at ha
    apply Polynomial.mem_degreeLE.mpr
    exact (triple_fixed_degreeLE e f a Q n hq).trans (by exact_mod_cast (show a+n+2 ≤ m+n+2 by omega))
  exact Polynomial.mem_degreeLE.mp (hs hin)
theorem cb:0=0:=rfl
end
mutual
theorem triple_degreeLT_first (e f : Bool) (P Q : ℚ[X]) (m n : ℕ)
    (hp : P.degree < m) (hq : Q.degree ≤ n) :
    (tripleMap e f P Q).degree < m + n + 2 := by
  have hin : P ∈ Submodule.span ℚ (paritySeq e '' Set.Iio m) := by
    rw [(paritySeq e).span_degreeLT (fun i hi => paritySeq_unit e i)]
    exact Polynomial.mem_degreeLT.mpr hp
  have hs : Submodule.span ℚ (paritySeq e '' Set.Iio m) ≤
      (Polynomial.degreeLT ℚ (m + n + 2)).comap ((tripleMap e f).flip Q) := by
    apply Submodule.span_le.mpr
    rintro p ⟨a,ha,rfl⟩
    change a < m at ha
    apply Polynomial.mem_degreeLT.mpr
    exact (triple_fixed_degreeLE e f a Q n hq).trans_lt (by exact_mod_cast (show a+n+2 < m+n+2 by omega))
  exact Polynomial.mem_degreeLT.mp (hs hin)
theorem cc:0=0:=rfl
end
mutual
theorem monomial_sub_factor_degreeLT (e : Bool) (a : ℕ) :
    ((X : ℚ[X]) ^ a - parityFactor e a).degree < a := by
  have hp : (X : ℚ[X]) ^ a ≠ 0 := (monic_X.pow a).ne_zero
  have hq := (parityFactor_monic e a).ne_zero
  have hd : ((X : ℚ[X]) ^ a).degree = (parityFactor e a).degree := by
    rw [degree_eq_natDegree hp,degree_eq_natDegree hq,natDegree_X_pow,parityFactor_degree]
  have hl : ((X : ℚ[X]) ^ a).leadingCoeff = (parityFactor e a).leadingCoeff := by
    rw [(monic_X.pow a).leadingCoeff,(parityFactor_monic e a).leadingCoeff]
  simpa using ((X : ℚ[X]) ^ a).degree_sub_lt_left hd hp hl
theorem cd:0=0:=rfl
end
mutual
theorem triple_monomial_top (e f : Bool) (a b : ℕ) :
    (tripleMap e f (X ^ a) (X ^ b)).coeff (a + b + 2) = (basisPoly e f a b).leadingCoeff := by
  have h1 : (tripleMap e f (X ^ a - parityFactor e a) (X ^ b)).coeff (a+b+2) = 0 := by
    apply Polynomial.coeff_eq_zero_of_degree_lt
    exact triple_degreeLT_first e f _ _ a b (monomial_sub_factor_degreeLT e a) (by simp)
  have h2 : (tripleMap e f (parityFactor e a) (X ^ b - parityFactor f b)).coeff (a+b+2) = 0 := by
    apply Polynomial.coeff_eq_zero_of_degree_lt
    exact triple_fixed_degreeLT e f a _ b (monomial_sub_factor_degreeLT f b)
  rw [map_sub,LinearMap.sub_apply,Polynomial.coeff_sub,sub_eq_zero] at h1
  rw [map_sub,Polynomial.coeff_sub,tripleMap_basis,sub_eq_zero] at h2
  rw [h1,h2,← basisPoly_degree e f a b,Polynomial.coeff_natDegree]
theorem ce:0=0:=rfl
end
mutual
theorem triple_monomial_degree (e f : Bool) (a b : ℕ) :
    (tripleMap e f (X ^ a) (X ^ b)).natDegree = a+b+2 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_degree_le.mpr (triple_degreeLE e f _ _ a b (by simp) (by simp))
  · rw [triple_monomial_top]
    exact ne_of_gt (basisPoly_lc_pos e f a b)
theorem cf:0=0:=rfl
end
mutual
theorem triple_monomial_lc_pos (e f : Bool) (a b : ℕ) :
    0 < (tripleMap e f (X ^ a) (X ^ b)).leadingCoeff := by
  rw [← Polynomial.coeff_natDegree,triple_monomial_degree,triple_monomial_top]
  exact basisPoly_lc_pos e f a b
theorem cg:0=0:=rfl
end
end
end U4MapOddSeries
namespace U4MapOddCentral
open Polynomial
noncomputable section
def parityMoment (P : ℚ[X]) (n : ℕ) : ℚ :=
  ∑ p ∈ Finset.range (n + 1),
    if (n - p) % 2 = 0 then (p : ℚ) * P.eval ((p : ℚ) ^ 2) else 0
def paritySum (P : ℚ[X]) (n : ℕ) : ℚ :=
  ∑ p ∈ Finset.range (n + 1),
    if (n - p) % 2 = 0 then (p : ℚ) * (n - p : ℕ) * P.eval ((p : ℚ) ^ 2) else 0
mutual
theorem parityMoment_step (P : ℚ[X]) (n : ℕ) :
    parityMoment P (n + 2) = parityMoment P n +
      ((n + 2 : ℕ) : ℚ) * P.eval (((n + 2 : ℕ) : ℚ) ^ 2) := by
  unfold parityMoment
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have ho : (n + 2 - (n + 1)) % 2 = 1 := by omega
  simp only [ho, Nat.one_ne_zero, if_false, add_zero, Nat.sub_self, Nat.zero_mod, ite_true]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  have hpn : p ≤ n := by have := Finset.mem_range.mp hp; omega
  have he : (n + 2 - p) % 2 = (n - p) % 2 := by omega
  rw [he]
theorem bv:0=0:=rfl
end
mutual
theorem paritySum_step (P : ℚ[X]) (n : ℕ) :
    paritySum P (n + 2) = paritySum P n + 2 * parityMoment P n := by
  unfold paritySum parityMoment
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have ho : (n + 2 - (n + 1)) % 2 = 1 := by omega
  simp only [ho, Nat.one_ne_zero, if_false, add_zero, Nat.sub_self, Nat.zero_mod, ite_true,
    Nat.cast_zero, mul_zero, zero_mul]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hpn : p ≤ n := by have := Finset.mem_range.mp hp; omega
  have he : (n + 2 - p) % 2 = (n - p) % 2 := by omega
  have hn : n + 2 - p = n - p + 2 := by omega
  rw [he]
  by_cases hz : (n - p) % 2 = 0
  · simp only [if_pos hz, hn, Nat.cast_add, Nat.cast_ofNat]
    ring
  · simp [hz]
theorem bw:0=0:=rfl
end
mutual
theorem paritySum_second (P : ℚ[X]) (n : ℕ) :
    paritySum P (n + 4) - 2 * paritySum P (n + 2) + paritySum P n =
      2 * ((n + 2 : ℕ) : ℚ) * P.eval (((n + 2 : ℕ) : ℚ) ^ 2) := by
  have h1 := paritySum_step P n
  have h2 := paritySum_step P (n + 2)
  have h3 := parityMoment_step P n
  rw [show n + 2 + 2 = n + 4 by omega] at h2
  linear_combination h2 - h1 + 2 * h3
theorem bx:0=0:=rfl
end
abbrev paritySum_zero (P : ℚ[X]) : paritySum P 0 = 0 := by simp [paritySum]
abbrev paritySum_one (P : ℚ[X]) : paritySum P 1 = 0 := by
  norm_num [paritySum, Finset.sum_range_succ]
mutual
theorem paritySum_two (P : ℚ[X]) : paritySum P 2 = 0 := by
  simpa only [paritySum_zero, parityMoment, Finset.sum_range_one, Nat.sub_self,
    Nat.zero_mod, ite_true, Nat.cast_zero, zero_mul, mul_zero, zero_add] using paritySum_step P 0
theorem bz:0=0:=rfl
end
mutual
theorem paritySum_three (P : ℚ[X]) : paritySum P 3 = 2 * P.eval 1 := by
  have h := paritySum_step P 1
  norm_num [paritySum_one, parityMoment, Finset.sum_range_succ] at h
  exact h
theorem ca:0=0:=rfl
end
mutual
theorem antiMap_three (P : ℚ[X]) : (antiMap true P).eval 3 = 2 * P.eval 1 := by
  have h := antiMap_second true P 1
  have h1 : (antiMap true P).eval 1 = 0 := antiMap_boundary true P
  have hn := antiMap_neg true P 1
  norm_num at h
  rw [h1, hn, h1] at h
  simpa using h
theorem cb:0=0:=rfl
end
mutual
theorem paritySum_eq_antiMap (P : ℚ[X]) (e : Bool) (t : ℕ) :
    paritySum P (2 * t + if e then 1 else 0) =
      (antiMap e P).eval ((2 * t + if e then 1 else 0 : ℕ) : ℚ) := by
  induction t using Nat.twoStepInduction with
  | zero =>
    cases e
    · simpa only [Bool.false_eq_true, ite_false, Nat.mul_zero, Nat.add_zero, Nat.cast_zero]
        using (paritySum_zero P).trans (antiMap_zero false P).symm
    · simpa only [ite_true, Nat.mul_zero, Nat.zero_add, Nat.cast_one]
        using (paritySum_one P).trans (antiMap_boundary true P).symm
  | one =>
    cases e
    · simpa using (paritySum_two P).trans (antiMap_boundary false P).symm
    · simpa using (paritySum_three P).trans (antiMap_three P).symm
  | more t ih0 ih1 =>
    let b : ℕ := if e then 1 else 0
    have hsum := paritySum_second P (2 * t + b)
    have hpoly := antiMap_second e P ((2 * t + b : ℕ) + 2)
    have h0 : 2 * t + b + 4 = 2 * (t + 2) + b := by omega
    have h1 : 2 * t + b + 2 = 2 * (t + 1) + b := by omega
    have hplus : ((2 * t + b : ℕ) : ℚ) + 2 + 2 = (2 * (t + 2) + b : ℕ) := by
      push_cast; ring
    have hmid : ((2 * t + b : ℕ) : ℚ) + 2 = (2 * (t + 1) + b : ℕ) := by
      push_cast; ring
    have hminus : ((2 * t + b : ℕ) : ℚ) + 2 - 2 = (2 * t + b : ℕ) := by ring
    rw [hplus, hminus, hmid] at hpoly
    rw [h0, h1, ih0, ih1] at hsum
    change paritySum P (2 * (t + 2) + b) = _
    linear_combination hsum - hpoly
theorem cc:0=0:=rfl
end
end
end U4MapOddCentral
namespace U4MapPolynomialTerms
noncomputable section
variable {I J : Type}
def scale (c : ℚ) (L : Terms I) : Terms I := L.map (fun t => (c * t.1,t.2))
mutual
theorem TopBound.scale {d : I → ℕ} {D : ℕ} {L : Terms I} (h : TopBound d D L)
    (c : ℚ) (hc : 0 ≤ c) : TopBound d D (scale c L) where
  bound t ht := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    exact h.bound u hu
  nonneg t ht hd := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    exact mul_nonneg hc (h.nonneg u hu hd)
theorem ar:0=0:=rfl
end
mutual
theorem Good.scale {d : I → ℕ} {D : ℕ} {L : Terms I} (h : Good d D L)
    (c : ℚ) (hc : 0 < c) : Good d D (scale c L) where
  toTopBound := h.toTopBound.scale c hc.le
  positive := by
    obtain ⟨t,ht,hd,hp⟩ := h.positive
    exact ⟨(c * t.1,t.2),List.mem_map.mpr ⟨t,ht,rfl⟩,hd,mul_pos hc hp⟩
theorem as:0=0:=rfl
end
mutual
theorem TopBound.degree_shift {d e : I → ℕ} {D s : ℕ} {L : Terms I}
    (h : TopBound d D L) (he : ∀ i, e i = d i + s) : TopBound e (D+s) L where
  bound t ht := by rw [he]; exact Nat.add_le_add_right (h.bound t ht) s
  nonneg t ht hd := h.nonneg t ht (by rw [he] at hd; omega)
theorem au:0=0:=rfl
end
mutual
theorem Good.degree_shift {d e : I → ℕ} {D s : ℕ} {L : Terms I}
    (h : Good d D L) (he : ∀ i, e i = d i + s) : Good e (D+s) L where
  toTopBound := h.toTopBound.degree_shift he
  positive := by
    obtain ⟨t,ht,hd,hp⟩ := h.positive
    exact ⟨t,ht,by rw [he,hd],hp⟩
theorem av:0=0:=rfl
end
mutual
theorem TopBound.flatten {d : I → ℕ} {D : ℕ} {L : List (Terms I)}
    (h : ∀ M ∈ L, TopBound d D M) : TopBound d D L.flatten where
  bound t ht := by
    obtain ⟨M,hM,ht⟩ := List.mem_flatten.mp ht
    exact (h M hM).bound t ht
  nonneg t ht hd := by
    obtain ⟨M,hM,ht⟩ := List.mem_flatten.mp ht
    exact (h M hM).nonneg t ht hd
theorem ax:0=0:=rfl
end
mutual
theorem Good.flatten {d : I → ℕ} {D : ℕ} {L : List (Terms I)}
    (h : ∀ M ∈ L, TopBound d D M) (hp : ∃ M ∈ L, Good d D M) : Good d D L.flatten where
  toTopBound := TopBound.flatten h
  positive := by
    obtain ⟨M,hM,hgood⟩ := hp
    obtain ⟨t,ht,hd,hp⟩ := hgood.positive
    exact ⟨t,List.mem_flatten.mpr ⟨M,hM,ht⟩,hd,hp⟩
theorem ay:0=0:=rfl
end
end
end U4MapPolynomialTerms
namespace U4MapPolynomialColumns
open Polynomial U4MapPolynomialTerms U4MapOddCentral U4MapOddSeries
noncomputable section
variable {I : Type} [Fintype I]
def degree (m : I → ℕ) : ℕ := ∑ i, m i
mutual
theorem degree_option (m : Option I → ℕ) : degree m = m none + ∑ i, m (some i) := by
  simp only [degree,Fintype.sum_option]
theorem aa:0=0:=rfl
end
def mergeExponent (m : Option I → ℕ) (t r : ℕ) : Option (Option I) → ℕ
  | none => t-r
  | some none => r
  | some (some i) => m (some i)
mutual
theorem mergeExponent_degree (m : Option I → ℕ) (t r : ℕ) (hr : r ≤ t) :
    degree (mergeExponent m t r) = t + ∑ i, m (some i) := by
  simp only [degree,Fintype.sum_option,mergeExponent]
  omega
theorem ab:0=0:=rfl
end
def mergeColumn (e : Bool) (m : Option I → ℕ) : Terms (Option (Option I) → ℕ) :=
  let P := innerMap e ((Polynomial.X : ℚ[X]) ^ m none)
  (List.range (P.natDegree+1)).flatMap (fun t =>
    (List.range (t+1)).map (fun r =>
      (P.coeff t * (Nat.choose (2*t+1) (2*r) : ℚ),mergeExponent m t r)))
mutual
theorem inner_monomial_lc_pos (e : Bool) (a : ℕ) :
    0 < (innerMap e ((Polynomial.X : ℚ[X]) ^ a)).leadingCoeff := by
  rw [innerMap_leadingCoeff e _ (monic_X.pow a).ne_zero,(monic_X.pow a).leadingCoeff]
  positivity
theorem ac:0=0:=rfl
end
mutual
theorem mergeColumn_good (e : Bool) (m : Option I → ℕ) :
    Good degree (degree m + 1) (mergeColumn e m) := by
  let P := innerMap e ((Polynomial.X : ℚ[X]) ^ m none)
  have hPdeg : P.natDegree = m none + 1 := by
    dsimp only [P]
    rw [innerMap_degree e _ (monic_X.pow _).ne_zero,natDegree_X_pow]
  have hPlc : 0 < P.leadingCoeff := inner_monomial_lc_pos e (m none)
  have hdeg := degree_option m
  constructor
  · constructor
    · intro u hu
      obtain ⟨t,ht,hu⟩ := List.mem_flatMap.mp hu
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
      have ht' : t ≤ P.natDegree := Nat.le_of_lt_succ (List.mem_range.mp ht)
      have hr' : r ≤ t := Nat.le_of_lt_succ (List.mem_range.mp hr)
      change degree (mergeExponent m t r) ≤ degree m + 1
      rw [mergeExponent_degree m t r hr']
      omega
    · intro u hu hd
      obtain ⟨t,ht,hu⟩ := List.mem_flatMap.mp hu
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
      have ht' : t ≤ P.natDegree := Nat.le_of_lt_succ (List.mem_range.mp ht)
      have hr' : r ≤ t := Nat.le_of_lt_succ (List.mem_range.mp hr)
      change degree (mergeExponent m t r) = degree m + 1 at hd
      rw [mergeExponent_degree m t r hr'] at hd
      have he : t = P.natDegree := by omega
      change 0 ≤ P.coeff t * (Nat.choose (2*t+1) (2*r) : ℚ)
      rw [he,Polynomial.coeff_natDegree]
      exact mul_nonneg hPlc.le (Nat.cast_nonneg _)
  · refine ⟨(P.coeff P.natDegree * (Nat.choose (2*P.natDegree+1) 0 : ℚ),
      mergeExponent m P.natDegree 0),?_,?_,?_⟩
    · apply List.mem_flatMap.mpr
      refine ⟨P.natDegree,List.mem_range.mpr (Nat.lt_succ_self _),?_⟩
      exact List.mem_map.mpr ⟨0,List.mem_range.mpr (Nat.succ_pos _),rfl⟩
    · rw [mergeExponent_degree m P.natDegree 0 (Nat.zero_le _)]
      omega
    · rw [Nat.choose_zero_right,Nat.cast_one,mul_one,Polynomial.coeff_natDegree]
      exact hPlc
theorem ad:0=0:=rfl
end
def tripleExponent (m : Option (Option I) → ℕ) (t : ℕ) : Option I → ℕ
  | none => t
  | some i => m (some (some i))
mutual
theorem tripleExponent_degree (m : Option (Option I) → ℕ) (t : ℕ) :
    degree (tripleExponent m t) = t + ∑ i, m (some (some i)) := by
  simp only [degree,Fintype.sum_option,tripleExponent]
theorem ae:0=0:=rfl
end
def tripleColumn (e f : Bool) (m : Option (Option I) → ℕ) : Terms (Option I → ℕ) :=
  scale (1/2) (rename (tripleExponent m)
    (ofPolynomial (tripleMap e f (Polynomial.X ^ m none) (Polynomial.X ^ m (some none)))))
mutual
theorem tripleColumn_good (e f : Bool) (m : Option (Option I) → ℕ) :
    Good degree (degree m + 2) (tripleColumn e f m) := by
  let P := tripleMap e f (Polynomial.X ^ m none) (Polynomial.X ^ m (some none))
  have hPdeg : P.natDegree = m none + m (some none) + 2 := triple_monomial_degree e f _ _
  have hPlc : 0 < P.leadingCoeff := triple_monomial_lc_pos e f _ _
  have hg := (ofPolynomial_good P hPlc).degree_shift
    (e := fun t : ℕ => t + ∑ i, m (some (some i))) (s := ∑ i, m (some (some i))) (fun _ => rfl)
  have hr := hg.rename (tripleExponent m) (tripleExponent_degree m)
  have hs := hr.scale (1/2) (by norm_num)
  have hd : P.natDegree + ∑ i, m (some (some i)) = degree m + 2 := by
    simp only [degree,Fintype.sum_option]
    omega
  simpa only [tripleColumn,← hd] using hs
theorem af:0=0:=rfl
end
end
end U4MapPolynomialColumns
namespace U4MapOddSeries
open Polynomial U4MapOddCentral
noncomputable section
def seriesMap (e : Bool) : ℚ[X] →ₗ[ℚ] PS where
  toFun P := PowerSeries.mk (fun n =>
    if n % 2 = (if e then 1 else 0) then (n : ℚ) * P.eval ((n : ℚ) ^ 2) else 0)
  map_add' P Q := by
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_mk,map_add,Polynomial.eval_add]
    by_cases h : n % 2 = (if e then 1 else 0)
    · simp only [if_pos h]; ring
    · simp only [if_neg h]; ring
  map_smul' c P := by
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_mk,PowerSeries.coeff_smul,Polynomial.smul_eq_C_mul,
      Polynomial.eval_mul,Polynomial.eval_C,smul_eq_mul,RingHom.id_apply]
    by_cases h : n % 2 = (if e then 1 else 0)
    · simp only [if_pos h]; ring
    · simp only [if_neg h]; ring
mutual
theorem seriesMap_basis (e : Bool) (a : ℕ) :
    seriesMap e (parityFactor e a) = if e then oddSeries a else evenSeries a := by
  cases e <;> rfl
theorem ch:0=0:=rfl
end
mutual
theorem coeff_seriesMap (e : Bool) (P : ℚ[X]) (n : ℕ) :
    PowerSeries.coeff n (seriesMap e P) =
      if n % 2 = (if e then 1 else 0) then (n : ℚ) * P.eval ((n : ℚ)^2) else 0 := by
  change PowerSeries.coeff n (PowerSeries.mk (fun m : ℕ =>
    if m % 2 = (if e then 1 else 0) then (m : ℚ) * P.eval ((m : ℚ)^2) else 0) : PS) = _
  rw [PowerSeries.coeff_mk]
theorem ci:0=0:=rfl
end
mutual
theorem basis_series (e f : Bool) (a b : ℕ) :
    seriesMap e (parityFactor e a) * seriesMap f (parityFactor f b) * evenSeries 0 =
      seriesMap (Bool.xor e f) (basisPoly e f a b) := by
  cases e <;> cases f
  · simp only [seriesMap_basis,Bool.false_eq_true,ite_false,ite_true]
    apply PowerSeries.ext
    intro n
    rw [coeff_eeSeries,coeff_seriesMap]
    rfl
  · simp only [seriesMap_basis,Bool.false_eq_true,ite_false,ite_true]
    apply PowerSeries.ext
    intro n
    rw [coeff_eoSeries,coeff_seriesMap]
    rfl
  · simp only [seriesMap_basis,Bool.false_eq_true,ite_false,ite_true]
    rw [mul_comm (oddSeries a) (evenSeries b)]
    apply PowerSeries.ext
    intro n
    rw [coeff_eoSeries,coeff_seriesMap]
    rfl
  · simp only [seriesMap_basis,Bool.false_eq_true,ite_false,ite_true]
    apply PowerSeries.ext
    intro n
    rw [coeff_ooSeries,coeff_seriesMap]
    rfl
theorem cj:0=0:=rfl
end
mutual
theorem triple_series (e f : Bool) (P Q : ℚ[X]) :
    seriesMap (Bool.xor e f) (tripleMap e f P Q) =
      seriesMap e P * seriesMap f Q * evenSeries 0 := by
  have hb (a : ℕ) :
      (seriesMap (Bool.xor e f)).comp (tripleMap e f (parityFactor e a)) =
        (LinearMap.mulRight ℚ (evenSeries 0)).comp
          ((LinearMap.mulLeft ℚ (seriesMap e (parityFactor e a))).comp (seriesMap f)) := by
    apply (parityBasis f).ext
    intro b
    rw [parityBasis_apply]
    change seriesMap (Bool.xor e f) (tripleMap e f (parityFactor e a) (parityFactor f b)) =
      seriesMap e (parityFactor e a) * seriesMap f (parityFactor f b) * evenSeries 0
    rw [tripleMap_basis]
    exact (basis_series e f a b).symm
  have he : (seriesMap (Bool.xor e f)).comp ((tripleMap e f).flip Q) =
      (LinearMap.mulRight ℚ (seriesMap f Q * evenSeries 0)).comp (seriesMap e) := by
    apply (parityBasis e).ext
    intro a
    rw [parityBasis_apply]
    have h := LinearMap.congr_fun (hb a) Q
    simpa only [LinearMap.comp_apply,LinearMap.flip_apply,LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply,mul_assoc] using h
  simpa only [LinearMap.comp_apply,LinearMap.flip_apply,LinearMap.mulRight_apply,mul_assoc]
    using LinearMap.congr_fun he P
theorem ck:0=0:=rfl
end
end
end U4MapOddSeries
namespace U4MapOddCentral
open Polynomial
noncomputable section
mutual
theorem paritySum_eq_antiMap_nat (P : ℚ[X]) (e : Bool) (n : ℕ)
    (he : n % 2 = (if e then 1 else 0)) :
    paritySum P n = (antiMap e P).eval (n : ℚ) := by
  have hd := Nat.mod_add_div n 2
  have hn : 2 * (n / 2) + (if e then 1 else 0) = n := by omega
  simpa only [hn] using paritySum_eq_antiMap P e (n / 2)
theorem cd:0=0:=rfl
end
mutual
theorem signed_merge_nat (P : ℚ[X]) (e : Bool) (n m : ℕ)
    (he : (n + m) % 2 = (if e then 1 else 0)) :
    paritySum P (n + m) +
      (if m ≤ n then paritySum P (n - m) else -paritySum P (m - n)) =
      (antiMap e P).eval ((n : ℚ) + m) + (antiMap e P).eval ((n : ℚ) - m) := by
  rw [paritySum_eq_antiMap_nat P e (n+m) he,Nat.cast_add]
  congr 1
  by_cases h : m ≤ n
  · have hp : (n - m) % 2 = (if e then 1 else 0) := by omega
    rw [if_pos h,paritySum_eq_antiMap_nat P e (n-m) hp,Nat.cast_sub h]
  · have h' : n ≤ m := by omega
    have hp : (m - n) % 2 = (if e then 1 else 0) := by omega
    rw [if_neg h,paritySum_eq_antiMap_nat P e (m-n) hp,Nat.cast_sub h']
    have hn : (n : ℚ) - m = -((m : ℚ) - n) := by ring
    rw [hn,antiMap_neg]
theorem ce:0=0:=rfl
end
end
end U4MapOddCentral
namespace U4MapFPSKernel
open PowerSeries
noncomputable section
def Cat : PowerSeries ℚ := PowerSeries.mk (fun n => (catalan n : ℚ))
abbrev Cat_zero : constantCoeff Cat = 1 := by simp [Cat]
mutual
theorem Cat_quadratic : Cat = 1 + X * Cat ^ 2 := by
  ext n
  cases n with
  | zero => simp [Cat]
  | succ n =>
    rw [show coeff (n + 1) Cat = (catalan (n + 1) : ℚ) by simp [Cat]]
    rw [map_add, PowerSeries.coeff_one, if_neg (by omega), zero_add,
      PowerSeries.coeff_succ_X_mul, pow_two, PowerSeries.coeff_mul]
    simp only [Cat, PowerSeries.coeff_mk]
    exact_mod_cast catalan_succ' n
theorem aa:0=0:=rfl
end
def Disk : PowerSeries ℚ := PowerSeries.expand 2 (by decide) Cat
abbrev Disk_zero : constantCoeff Disk = 1 := by
  simp [Disk, Cat_zero]
mutual
theorem Disk_quadratic : Disk = 1 + X ^ 2 * Disk ^ 2 := by
  have h := congrArg (PowerSeries.expand 2 (by decide) : PowerSeries ℚ → PowerSeries ℚ)
    Cat_quadratic
  simpa only [Disk, map_add, map_one, map_mul, map_pow, PowerSeries.expand_X] using h
theorem ab:0=0:=rfl
end
def Z : PowerSeries ℚ := X * Disk
abbrev Z_zero : constantCoeff Z = 0 := by simp [Z]
mutual
theorem Z_quadratic : Z = X * (1 + Z ^ 2) := by
  calc
    Z = X * Disk := rfl
    _ = X * (1 + X ^ 2 * Disk ^ 2) := congrArg (X * ·) Disk_quadratic
    _ = X * (1 + Z ^ 2) := by unfold Z; ring
theorem ac:0=0:=rfl
end
def S : PowerSeries ℚ := 1 - 2 * X * Z
abbrev S_zero : constantCoeff S = 1 := by simp [S]
mutual
theorem S_square : S ^ 2 = 1 - 4 * X ^ 2 := by
  unfold S
  linear_combination (-4 * (X : PowerSeries ℚ)) * Z_quadratic
theorem ad:0=0:=rfl
end
def H : PowerSeries ℚ := PowerSeries.invOfUnit S (1 : ℚˣ)
abbrev S_mul_H : S * H = 1 := PowerSeries.mul_invOfUnit _ _ S_zero
abbrev H_zero : constantCoeff H = 1 := by
  simp [H, PowerSeries.constantCoeff_invOfUnit]
mutual
theorem H_ode : (1 - 4 * X ^ 2) * PowerSeries.derivative ℚ H = 4 * X * H := by
  have hp : PowerSeries.derivative ℚ S * H + S * PowerSeries.derivative ℚ H = 0 := by
    have h := congrArg (PowerSeries.derivative ℚ) S_mul_H
    simpa only [Derivation.leibniz, smul_eq_mul, PowerSeries.derivative_one,
      mul_comm, add_comm] using h
  have hd4 : PowerSeries.derivative ℚ (4 : PowerSeries ℚ) = 0 :=
    (PowerSeries.derivative ℚ).map_natCast 4
  have hs : 2 * S * PowerSeries.derivative ℚ S = -8 * X := by
    have h := congrArg (PowerSeries.derivative ℚ) S_square
    simp only [PowerSeries.derivative_pow, Nat.cast_ofNat, Nat.reduceSub,
      pow_one, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz,
      Derivation.map_natCast, smul_eq_mul, PowerSeries.derivative_X,
      hd4, zero_mul, mul_zero, zero_add, add_zero, mul_one, zero_sub, mul_assoc] at h
    linear_combination h
  have hz : (2 : PowerSeries ℚ) *
      ((1 - 4 * X ^ 2) * PowerSeries.derivative ℚ H - 4 * X * H) = 0 := by
    linear_combination 2 * S * hp - H * hs - 2 * (PowerSeries.derivative ℚ H) * S_square
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by
    have ht : (2 : PowerSeries ℚ) = C (2 : ℚ) := by
      rw [show (2 : ℚ) = 1 + 1 by norm_num, map_add, map_one]
      ring
    intro he
    have he' : C (2 : ℚ) = C 0 := by simpa only [ht, map_zero] using he
    have he'' := PowerSeries.C_injective he'
    norm_num at he'' ))
theorem ae:0=0:=rfl
end
mutual
theorem coeff_nat_mul (c n : ℕ) (F : PowerSeries ℚ) :
    coeff n ((c : PowerSeries ℚ) * F) = (c : ℚ) * coeff n F := by
  have hc : (c : PowerSeries ℚ) = C (c : ℚ) := by simp
  rw [hc, PowerSeries.coeff_C_mul]
theorem af:0=0:=rfl
end
mutual
theorem coeff_four_mul (n : ℕ) (F : PowerSeries ℚ) :
    coeff n ((4 : PowerSeries ℚ) * F) = (4 : ℚ) * coeff n F := by
  change coeff n (C (4 : ℚ) * F) = _
  exact PowerSeries.coeff_C_mul _ _ _
theorem ag:0=0:=rfl
end
mutual
theorem H_one : coeff 1 H = 0 := by
  have h := congrArg (coeff 0) H_ode
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_four_mul,
    PowerSeries.coeff_X_pow_mul', mul_assoc, coeff_four_mul] at h
  simpa [PowerSeries.coeff_derivative] using h
theorem ah:0=0:=rfl
end
mutual
theorem H_step (n : ℕ) :
    ((n : ℚ) + 2) * coeff (n + 2) H = 4 * ((n : ℚ) + 1) * coeff n H := by
  have hshift : coeff (n + 1) (X ^ 2 * PowerSeries.derivative ℚ H) =
      (n : ℚ) * coeff n H := by
    cases n with
    | zero => simp [PowerSeries.coeff_X_pow_mul']
    | succ n =>
      rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      push_cast
      ring
  have h := congrArg (coeff (n + 1)) H_ode
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_four_mul,
    hshift, mul_assoc, coeff_four_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_derivative] at h
  push_cast at h
  linear_combination h
theorem ai:0=0:=rfl
end
mutual
theorem H_even (v : ℕ) : coeff (2 * v) H = (Nat.centralBinom v : ℚ) := by
  induction v with
  | zero => simpa only [Nat.mul_zero, PowerSeries.coeff_zero_eq_constantCoeff,
      H_zero, Nat.centralBinom_zero, Nat.cast_one]
  | succ v ih =>
    have h := H_step (2 * v)
    have hc := congrArg (fun n : ℕ => (n : ℚ)) (Nat.succ_mul_centralBinom_succ v)
    rw [ih] at h
    push_cast at h hc
    rw [show 2 * (v + 1) = 2 * v + 2 by omega]
    apply mul_left_cancel₀ (show (2 : ℚ) * v + 2 ≠ 0 by positivity)
    linear_combination h - 2 * hc
theorem aj:0=0:=rfl
end
mutual
theorem H_odd (v : ℕ) : coeff (2 * v + 1) H = 0 := by
  induction v with
  | zero => simpa using H_one
  | succ v ih =>
    have h := H_step (2 * v + 1)
    rw [ih] at h
    push_cast at h
    rw [show 2 * (v + 1) + 1 = (2 * v + 1) + 2 by omega]
    apply mul_left_cancel₀ (show (2 : ℚ) * v + 1 + 2 ≠ 0 by positivity)
    simpa only [mul_zero] using h
theorem ak:0=0:=rfl
end
end
end U4MapFPSKernel
namespace U4MapKernelHeat
noncomputable section
def K (n k : ℕ) : ℚ :=
  if k ≤ n ∧ (n - k) % 2 = 0 then (Nat.choose n ((n - k) / 2) : ℚ) else 0
abbrev K_zero (k : ℕ) : K 0 k = if k = 0 then 1 else 0 := by
  cases k <;> simp [K]
abbrev K_gt (n k : ℕ) (h : n < k) : K n k = 0 := by
  simp [K, show ¬ k ≤ n by omega]
mutual
theorem K_heat (n k : ℕ) : K (n + 1) (k + 1) = K n k + K n (k + 2) := by
  by_cases hkn : k ≤ n
  · by_cases he : (n - k) % 2 = 0
    · by_cases hkn2 : k + 2 ≤ n
      · have he2 : (n - (k + 2)) % 2 = 0 := by omega
        have hs : (n + 1 - (k + 1)) / 2 = (n - k) / 2 := by omega
        have ht : 0 < (n - k) / 2 := by omega
        have ht2 : (n - (k + 2)) / 2 = (n - k) / 2 - 1 := by omega
        simp only [K, show k + 1 ≤ n + 1 by omega,
          show (n + 1 - (k + 1)) % 2 = 0 by omega,
          hkn, he, hkn2, he2, and_self, if_true, hs, ht2]
        exact_mod_cast (Nat.choose_succ_left n ((n - k) / 2) ht).trans (Nat.add_comm _ _)
      · have hn : n = k := by omega
        subst n
        simp [K]
    · have he1 : (n + 1 - (k + 1)) % 2 ≠ 0 := by omega
      have hz : K n (k + 2) = 0 := by
        by_cases hkn2 : k + 2 ≤ n
        · have he2 : (n - (k + 2)) % 2 ≠ 0 := by omega
          simp [K, he2]
        · simp [K, hkn2]
      rw [hz]
      simp [K, he, he1]
  · have hz : K (n + 1) (k + 1) = 0 := K_gt _ _ (by omega)
    rw [hz, K_gt _ _ (by omega), K_gt _ _ (by omega)]
    ring
theorem aa:0=0:=rfl
end
mutual
theorem K_even_zero (v : ℕ) : K (2 * v) 0 = (Nat.centralBinom v : ℚ) := by
  simp [K, Nat.centralBinom, Nat.mul_div_left]
theorem ab:0=0:=rfl
end
abbrev K_odd_zero (v : ℕ) : K (2 * v + 1) 0 = 0 := by simp [K]
end
end U4MapKernelHeat
namespace U4MapKernelGF
open PowerSeries U4MapFPSKernel U4MapKernelHeat
noncomputable section
def F (k : ℕ) : PowerSeries ℚ := Z ^ k * H
mutual
theorem F_heat (k : ℕ) : F (k + 1) = X * (F k + F (k + 2)) := by
  unfold F
  have h := congrArg (fun w : PowerSeries ℚ => Z ^ k * w * H) Z_quadratic
  linear_combination h
theorem aa:0=0:=rfl
end
mutual
theorem F_zero (k : ℕ) : constantCoeff (F k) = if k = 0 then 1 else 0 := by
  cases k <;> simp [F, Z_zero, H_zero]
theorem ab:0=0:=rfl
end
mutual
theorem H_coeff (n : ℕ) : coeff n H = K n 0 := by
  by_cases he : n % 2 = 0
  · have hn : n = 2 * (n / 2) := by omega
    rw [hn, H_even, K_even_zero]
  · have hn : n = 2 * (n / 2) + 1 := by omega
    rw [hn, H_odd, K_odd_zero]
theorem ac:0=0:=rfl
end
mutual
theorem F_coeff (n k : ℕ) : coeff n (F k) = K n k := by
  induction n generalizing k with
  | zero => simpa only [PowerSeries.coeff_zero_eq_constantCoeff, F_zero] using (K_zero k).symm
  | succ n ih =>
    cases k with
    | zero => simpa only [F, pow_zero, one_mul] using H_coeff (n + 1)
    | succ k =>
      rw [F_heat, PowerSeries.coeff_succ_X_mul, map_add, ih, ih, K_heat]
theorem ad:0=0:=rfl
end
mutual
theorem X_Z_derivative : X * PowerSeries.derivative ℚ Z = Z * H := by
  have hd2 : PowerSeries.derivative ℚ (2 : PowerSeries ℚ) = 0 :=
    (PowerSeries.derivative ℚ).map_natCast 2
  have hz : S * PowerSeries.derivative ℚ Z = 1 + Z ^ 2 := by
    have h := congrArg (PowerSeries.derivative ℚ) Z_quadratic
    simp only [Derivation.leibniz, map_add, PowerSeries.derivative_one,
      PowerSeries.derivative_pow, Nat.cast_ofNat, Nat.reduceSub,
      pow_one, PowerSeries.derivative_X, smul_eq_mul] at h
    unfold S
    linear_combination h
  have h := congrArg (fun w : PowerSeries ℚ => X * H * w) hz
  linear_combination h - (X * PowerSeries.derivative ℚ Z) * S_mul_H - H * Z_quadratic
theorem ae:0=0:=rfl
end
end
end U4MapKernelGF
namespace U4MapDressingKernel
open PowerSeries U4MapFPSKernel U4MapKernelHeat U4MapKernelGF
noncomputable section
abbrev PS := PowerSeries ℚ
def substZ : PS →ₐ[ℚ] PS := PowerSeries.substAlgHom
  (a := Z) (PowerSeries.HasSubst.of_constantCoeff_zero' Z_zero)
abbrev substZ_X : substZ (PowerSeries.X : PS) = Z := by
  rw [substZ,PowerSeries.substAlgHom_X]
abbrev substZ_C (c : ℚ) : substZ (PowerSeries.C c) = PowerSeries.C c :=
  substZ.commutes c
def dress (f : PS) : PS := H * substZ f
mutual
theorem substZ_trunc (f : PS) (n : ℕ) :
    substZ (PowerSeries.trunc n f : PS) =
      ∑ k ∈ Finset.range n, PowerSeries.C (PowerSeries.coeff k f) * Z ^ k := by
  rw [substZ,PowerSeries.substAlgHom_coe]
  change (PowerSeries.trunc n f).eval₂ PowerSeries.C Z = _
  exact PowerSeries.eval₂_trunc_eq_sum_range Z PowerSeries.C n f
theorem aa:0=0:=rfl
end
mutual
theorem coeff_dress (f : PS) (n : ℕ) :
    PowerSeries.coeff n (dress f) =
      ∑ k ∈ Finset.range (n+1), PowerSeries.coeff k f * K n k := by
  let r : PS := PowerSeries.mk (fun i => PowerSeries.coeff (i+(n+1)) f)
  have hf : f = PowerSeries.X^(n+1) * r + (PowerSeries.trunc (n+1) f : PS) :=
    PowerSeries.eq_X_pow_mul_shift_add_trunc (n+1) f
  have ht := congrArg (fun g : PS => PowerSeries.coeff n (H * substZ g)) hf
  rw [map_add substZ,map_mul substZ,map_pow substZ,substZ_X,substZ_trunc,mul_add,map_add] at ht
  have hz : PowerSeries.coeff n (H * (Z^(n+1) * substZ r)) = 0 := by
    have he : H * (Z^(n+1) * substZ r) =
        PowerSeries.X^(n+1) * (H * Disk^(n+1) * substZ r) := by
      rw [Z,mul_pow]
      ring
    rw [he,PowerSeries.coeff_X_pow_mul',if_neg (show ¬n+1 ≤ n by omega)]
  rw [hz,zero_add] at ht
  rw [dress,ht,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have he : H * (PowerSeries.C (PowerSeries.coeff k f) * Z^k) =
      PowerSeries.C (PowerSeries.coeff k f) * F k := by
    unfold F
    ring
  rw [he,PowerSeries.coeff_C_mul,F_coeff]
theorem ab:0=0:=rfl
end
end
end U4MapDressingKernel
namespace U4MapPolynomialIndex
open Equiv
noncomputable section
structure Index where
  Tail : Type
  finiteTail : Fintype Tail
  genus : ℕ
instance (A : Index) : Fintype A.Tail := A.finiteTail
noncomputable instance (A : Index) : DecidableEq A.Tail := Classical.decEq _
def rank (A : Index) : ℕ := 3*A.genus + Fintype.card A.Tail + 1
def merge (A : Index) (i : A.Tail) : Index :=
  ⟨{j : A.Tail // j ≠ i},inferInstance,A.genus⟩
def handle (A : Index) : Index := ⟨Option A.Tail,inferInstance,A.genus-1⟩
def left (A : Index) (S : Finset A.Tail) (g : ℕ) : Index := ⟨S,inferInstance,g⟩
def right (A : Index) (S : Finset A.Tail) (g : ℕ) : Index := ⟨{i : A.Tail // i ∉ S},inferInstance,g⟩
mutual
theorem card_without (A : Index) (i : A.Tail) :
    Fintype.card {j : A.Tail // j ≠ i} + 1 = Fintype.card A.Tail := by
  classical
  have h := Fintype.card_congr (Equiv.optionSubtypeNe i)
  simpa only [Fintype.card_option] using h
theorem aa:0=0:=rfl
end
mutual
theorem rank_merge (A : Index) (i : A.Tail) : rank (merge A i) + 1 = rank A := by
  have h := card_without A i
  dsimp only [rank,merge]
  omega
theorem ab:0=0:=rfl
end
mutual
theorem rank_handle (A : Index) (hg : 0 < A.genus) : rank (handle A) + 2 = rank A := by
  dsimp only [rank,handle]
  rw [Fintype.card_option]
  omega
theorem ac:0=0:=rfl
end
mutual
theorem card_partition (A : Index) (S : Finset A.Tail) :
    Fintype.card S + Fintype.card {i : A.Tail // i ∉ S} = Fintype.card A.Tail := by
  have h := Fintype.card_congr (Equiv.sumCompl (fun i : A.Tail => i ∈ S))
  simpa only [Fintype.card_sum] using h
theorem ad:0=0:=rfl
end
mutual
theorem rank_split (A : Index) (S : Finset A.Tail) (g1 g2 : ℕ) (hg : g1+g2=A.genus) :
    rank (left A S g1) + rank (right A S g2) = rank A + 1 := by
  have hc := card_partition A S
  dsimp only [rank,left,right]
  omega
theorem ae:0=0:=rfl
end
mutual
theorem merge_stable (A : Index) (hstable : 3 ≤ rank A)
    (hbase : ¬(A.genus=0 ∧ Fintype.card A.Tail=2)) (i : A.Tail) : 3 ≤ rank (merge A i) := by
  have h := rank_merge A i
  have hr : 4 ≤ rank A := by
    dsimp only [rank] at hstable ⊢
    omega
  omega
theorem af:0=0:=rfl
end
mutual
theorem handle_stable (A : Index) (hstable : 3 ≤ rank A)
    (hbase : ¬(A.genus=1 ∧ Fintype.card A.Tail=0)) (hg : 0 < A.genus) : 3 ≤ rank (handle A) := by
  have h := rank_handle A hg
  have hr : 5 ≤ rank A := by
    dsimp only [rank] at hstable ⊢
    omega
  omega
theorem ag:0=0:=rfl
end
mutual
theorem split_lower (A : Index) (S : Finset A.Tail) (g1 g2 : ℕ) (hg : g1+g2=A.genus)
    (hl : 3 ≤ rank (left A S g1)) (hr : 3 ≤ rank (right A S g2)) :
    rank (left A S g1) < rank A ∧ rank (right A S g2) < rank A := by
  have h := rank_split A S g1 g2 hg
  omega
theorem ah:0=0:=rfl
end
end
end U4MapPolynomialIndex
namespace U4MapPolynomialParity
open Equiv
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
def flag (b : Bool) : ℕ := if b then 1 else 0
def EvenSector (σ : Option I → Bool) : Prop := (flag (σ none) + ∑ i, flag (σ (some i))) % 2 = 0
def mergeSector (σ : Option I → Bool) (i : I) : Option {j : I // j ≠ i} → Bool
  | none => Bool.xor (σ none) (σ (some i))
  | some j => σ (some j.val)
mutual
theorem sum_without (f : I → ℕ) (i : I) :
    (∑ j : {j : I // j ≠ i}, f j.val) + f i = ∑ j, f j := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.erase i) (by simp) f]
  exact Finset.sum_erase_add _ _ (Finset.mem_univ i)
theorem aa:0=0:=rfl
end
abbrev flag_lt_two (b : Bool) : flag b < 2 := by cases b <;> decide
mutual
theorem flag_injective : Function.Injective flag := by
  intro b c h
  cases b <;> cases c <;> simp_all [flag]
theorem ab:0=0:=rfl
end
mutual
theorem flag_xor_mod (b c : Bool) : flag (Bool.xor b c) % 2 = (flag b + flag c) % 2 := by
  cases b <;> cases c <;> rfl
theorem ac:0=0:=rfl
end
mutual
theorem merge_even (σ : Option I → Bool) (h : EvenSector σ) (i : I) :
    EvenSector (mergeSector σ i) := by
  have hs := sum_without (fun j => flag (σ (some j))) i
  have hx := flag_xor_mod (σ none) (σ (some i))
  unfold EvenSector at *
  change (flag (Bool.xor (σ none) (σ (some i))) + ∑ j : {j : I // j ≠ i}, flag (σ (some j.val))) % 2 = 0
  omega
theorem ad:0=0:=rfl
end
def handleSector (σ : Option I → Bool) (e : Bool) : Option (Option I) → Bool
  | none => e
  | some none => Bool.xor e (σ none)
  | some (some i) => σ (some i)
mutual
theorem handle_mod (e b : Bool) : (flag e + flag (Bool.xor e b)) % 2 = flag b % 2 := by
  cases e <;> cases b <;> rfl
theorem ae:0=0:=rfl
end
mutual
theorem handle_even (σ : Option I → Bool) (h : EvenSector σ) (e : Bool) :
    EvenSector (handleSector σ e) := by
  have hx := handle_mod e (σ none)
  unfold EvenSector at *
  change (flag e + ∑ i : Option I, flag (handleSector σ e (some i))) % 2 = 0
  rw [Fintype.sum_option]
  change (flag e + (flag (Bool.xor e (σ none)) + ∑ i, flag (σ (some i)))) % 2 = 0
  omega
theorem af:0=0:=rfl
end
def parityBit (n : ℕ) : Bool := if n%2=0 then false else true
mutual
theorem parityBit_even (n : ℕ) : (flag (parityBit n) + n) % 2 = 0 := by
  have hn := Nat.mod_lt n (by norm_num : 0 < 2)
  by_cases h : n%2=0 <;> simp [parityBit,flag,h] <;> omega
theorem ag:0=0:=rfl
end
def leftSector (σ : Option I → Bool) (S : Finset I) : Option S → Bool
  | none => parityBit (∑ i : S, flag (σ (some i.val)))
  | some i => σ (some i.val)
def rightSector (σ : Option I → Bool) (S : Finset I) : Option {i : I // i ∉ S} → Bool
  | none => parityBit (∑ i : {i : I // i ∉ S}, flag (σ (some i.val)))
  | some i => σ (some i.val)
abbrev left_even (σ : Option I → Bool) (S : Finset I) : EvenSector (leftSector σ S) :=
  parityBit_even _
abbrev right_even (σ : Option I → Bool) (S : Finset I) : EvenSector (rightSector σ S) :=
  parityBit_even _
mutual
theorem split_xor (σ : Option I → Bool) (h : EvenSector σ) (S : Finset I) :
    Bool.xor (leftSector σ S none) (rightSector σ S none) = σ none := by
  have hs := (Equiv.sumCompl (fun i : I => i ∈ S)).sum_comp (fun i => flag (σ (some i)))
  rw [Fintype.sum_sum_type] at hs
  change (∑ i : S, flag (σ (some i.val))) + (∑ i : {i : I // i ∉ S}, flag (σ (some i.val))) = _ at hs
  have hl := parityBit_even (∑ i : S, flag (σ (some i.val)))
  have hr := parityBit_even (∑ i : {i : I // i ∉ S}, flag (σ (some i.val)))
  have hx := flag_xor_mod (leftSector σ S none) (rightSector σ S none)
  have hb := flag_lt_two (σ none)
  have hxb := flag_lt_two (Bool.xor (leftSector σ S none) (rightSector σ S none))
  unfold EvenSector at h
  apply flag_injective
  change flag (Bool.xor (parityBit (∑ i : S, flag (σ (some i.val))))
    (parityBit (∑ i : {i : I // i ∉ S}, flag (σ (some i.val))))) = flag (σ none)
  change flag (Bool.xor (parityBit (∑ i : S, flag (σ (some i.val))))
    (parityBit (∑ i : {i : I // i ∉ S}, flag (σ (some i.val))))) % 2 =
      (flag (parityBit (∑ i : S, flag (σ (some i.val)))) +
       flag (parityBit (∑ i : {i : I // i ∉ S}, flag (σ (some i.val))))) % 2 at hx
  change flag (Bool.xor (parityBit (∑ i : S, flag (σ (some i.val))))
    (parityBit (∑ i : {i : I // i ∉ S}, flag (σ (some i.val))))) < 2 at hxb
  omega
theorem ah:0=0:=rfl
end
end
end U4MapPolynomialParity
namespace U4MapPolynomialOperators
open Equiv U4MapPolynomialTerms U4MapPolynomialColumns U4MapPolynomialIndex
  U4MapPolynomialParity
noncomputable section
abbrev Exponents (A : Index) := Option A.Tail → ℕ
abbrev Family (A : Index) := (Option A.Tail → Bool) → Terms (Exponents A)
def mergeLabels (A : Index) (i : A.Tail) : Option A.Tail ≃ Option (Option {j : A.Tail // j ≠ i}) :=
  Equiv.optionCongr (Equiv.optionSubtypeNe i).symm
def mergeTerms (A : Index) (i : A.Tail) (e : Bool) (L : Terms (Exponents (merge A i))) :
    Terms (Exponents A) :=
  rename (fun m => m ∘ mergeLabels A i) (bind L (mergeColumn e))
mutual
theorem mergeTerms_good (A : Index) (i : A.Tail) (e : Bool) {D : ℕ}
    {L : Terms (Exponents (merge A i))} (hL : Good degree D L) :
    Good degree (D+1) (mergeTerms A i e L) := by
  have h := hL.bind (fun m => mergeColumn_good e m)
  exact h.rename _ (fun m => (mergeLabels A i).sum_comp m)
theorem aa:0=0:=rfl
end
def handleTerms (A : Index) (e f : Bool) (L : Terms (Exponents (handle A))) : Terms (Exponents A) :=
  bind L (tripleColumn e f)
abbrev handleTerms_good (A : Index) (e f : Bool) {D : ℕ}
    {L : Terms (Exponents (handle A))} (hL : Good degree D L) :
    Good degree (D+2) (handleTerms A e f L) :=
  hL.bind (fun m => tripleColumn_good e f m)
def splitExponent (A : Index) (S : Finset A.Tail)
    (m : (Option S → ℕ) × (Option {i : A.Tail // i ∉ S} → ℕ)) : Option (Option A.Tail) → ℕ
  | none => m.1 none
  | some none => m.2 none
  | some (some i) => if h : i ∈ S then m.1 (some ⟨i,h⟩) else m.2 (some ⟨i,h⟩)
mutual
theorem splitExponent_degree (A : Index) (S : Finset A.Tail)
    (m : (Option S → ℕ) × (Option {i : A.Tail // i ∉ S} → ℕ)) :
    degree (splitExponent A S m) = degree m.1 + degree m.2 := by
  classical
  have hs := (Equiv.sumCompl (fun i : A.Tail => i ∈ S)).sum_comp
    (fun i => if h : i ∈ S then m.1 (some ⟨i,h⟩) else m.2 (some ⟨i,h⟩))
  rw [Fintype.sum_sum_type] at hs
  have hs' : (∑ i : S, m.1 (some i)) + (∑ i : {i : A.Tail // i ∉ S}, m.2 (some i)) =
      ∑ i, if h : i ∈ S then m.1 (some ⟨i,h⟩) else m.2 (some ⟨i,h⟩) := by
    rw [← hs]
    apply congrArg₂ (·+·)
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Equiv.sumCompl_apply_inl,dif_pos i.2]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Equiv.sumCompl_apply_inr,dif_neg i.2]
  simp only [degree,Fintype.sum_option,splitExponent]
  omega
theorem ab:0=0:=rfl
end
def splitTerms (A : Index) (S : Finset A.Tail) (e f : Bool)
    (L : Terms (Option S → ℕ)) (M : Terms (Option {i : A.Tail // i ∉ S} → ℕ)) :
    Terms (Exponents A) :=
  bind (rename (splitExponent A S) (tensor L M)) (tripleColumn e f)
mutual
theorem splitTerms_good (A : Index) (S : Finset A.Tail) (e f : Bool) {D E : ℕ}
    {L : Terms (Option S → ℕ)} {M : Terms (Option {i : A.Tail // i ∉ S} → ℕ)}
    (hL : Good degree D L) (hM : Good degree E M) :
    Good degree (D+E+2) (splitTerms A S e f L M) := by
  have h := (hL.tensor hM).rename (splitExponent A S) (splitExponent_degree A S)
  exact h.bind (fun m => tripleColumn_good e f m)
theorem ac:0=0:=rfl
end
def constantTerms (A : Index) : Terms (Exponents A) := [(1,fun _ => 0)]
mutual
theorem constantTerms_good (A : Index) : Good degree 0 (constantTerms A) := by
  constructor
  · constructor
    · intro t ht
      have h : t = (1,fun _ => 0) := by simpa [constantTerms] using ht
      subst t
      simp [degree]
    · intro t ht hd
      have h : t = (1,fun _ => 0) := by simpa [constantTerms] using ht
      subst t
      norm_num
  · refine ⟨(1,fun _ => 0),List.mem_cons_self,?_,by norm_num⟩
    simp [degree]
theorem ad:0=0:=rfl
end
def rootExponent (A : Index) : Exponents A
  | none => 1
  | some _ => 0
mutual
theorem rootExponent_degree (A : Index) : degree (rootExponent A) = 1 := by
  simp [degree,Fintype.sum_option,rootExponent]
theorem ae:0=0:=rfl
end
def torusTerms (A : Index) : Terms (Exponents A) :=
  [(1/48,rootExponent A),(-1/12,fun _ => 0)]
mutual
theorem torusTerms_good (A : Index) : Good degree 1 (torusTerms A) := by
  constructor
  · constructor
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact (rootExponent_degree A).le
      · have h : t = (-1/12,fun _ => 0) := by simpa using ht
        subst t
        simp [degree]
    · intro t ht hd
      rcases List.mem_cons.mp ht with rfl | ht
      · norm_num
      · have h : t = (-1/12,fun _ => 0) := by simpa using ht
        subst t
        simp [degree] at hd
  · exact ⟨(1/48,rootExponent A),List.mem_cons_self,rootExponent_degree A,by norm_num⟩
theorem af:0=0:=rfl
end
end
end U4MapPolynomialOperators
namespace U4MapPolynomialFamily
open Equiv U4MapPolynomialTerms U4MapPolynomialColumns U4MapPolynomialIndex
  U4MapPolynomialParity U4MapPolynomialOperators
noncomputable section
abbrev Lower (A : Index) := (B : Index) → rank B < rank A → Family B
def collect {J K : Type} [Fintype J] (F : J → Terms K) : Terms K := by
  classical
  exact ((Finset.univ : Finset J).toList.map F).flatten
mutual
theorem collect_top {J K : Type} [Fintype J] {d : K → ℕ} {D : ℕ} {F : J → Terms K}
    (hF : ∀ j, TopBound d D (F j)) : TopBound d D (collect F) := by
  classical
  apply TopBound.flatten
  intro M hM
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hM
  exact hF j
theorem aa:0=0:=rfl
end
mutual
theorem collect_good {J K : Type} [Fintype J] {d : K → ℕ} {D : ℕ} {F : J → Terms K}
    (hF : ∀ j, TopBound d D (F j)) (hpos : ∃ j, Good d D (F j)) :
    Good d D (collect F) := by
  classical
  apply Good.flatten
  · intro M hM
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hM
    exact hF j
  · obtain ⟨j,hj⟩ := hpos
    exact ⟨F j,List.mem_map.mpr ⟨j,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩,hj⟩
theorem ab:0=0:=rfl
end
mutual
theorem TopBound.append_good_right {K : Type} {d : K → ℕ} {D : ℕ} {L M : Terms K}
    (hL : TopBound d D L) (hM : Good d D M) : Good d D (L++M) where
  toTopBound := hL.append hM.toTopBound
  positive := by
    obtain ⟨t,ht,hd,hp⟩ := hM.positive
    exact ⟨t,List.mem_append_right L ht,hd,hp⟩
theorem ac:0=0:=rfl
end
def mergePart (A : Index) (rec : Lower A) (σ : Option A.Tail → Bool) (i : A.Tail) :
    Terms (Exponents A) :=
  mergeTerms A i (Bool.xor (σ none) (σ (some i)))
    (rec (merge A i) (by have h := rank_merge A i; omega) (mergeSector σ i))
def handlePart (A : Index) (rec : Lower A) (σ : Option A.Tail → Bool) : Terms (Exponents A) :=
  if hg : 0 < A.genus then
    handleTerms A false (Bool.xor false (σ none))
      (rec (handle A) (by have h := rank_handle A hg; omega) (handleSector σ false)) ++
    handleTerms A true (Bool.xor true (σ none))
      (rec (handle A) (by have h := rank_handle A hg; omega) (handleSector σ true))
  else []
def splitPart (A : Index) (rec : Lower A) (σ : Option A.Tail → Bool)
    (T : Finset A.Tail × Fin (A.genus+1)) : Terms (Exponents A) :=
  if hl : 3 ≤ rank (left A T.1 T.2.val) then
    if hr : 3 ≤ rank (right A T.1 (A.genus-T.2.val)) then
      splitTerms A T.1 (leftSector σ T.1 none) (rightSector σ T.1 none)
        (rec (left A T.1 T.2.val)
          ((split_lower A T.1 T.2.val (A.genus-T.2.val) (by omega) hl hr).1) (leftSector σ T.1))
        (rec (right A T.1 (A.genus-T.2.val))
          ((split_lower A T.1 T.2.val (A.genus-T.2.val) (by omega) hl hr).2) (rightSector σ T.1))
    else []
  else []
def composite (A : Index) (rec : Lower A) (σ : Option A.Tail → Bool) : Terms (Exponents A) :=
  collect (mergePart A rec σ) ++ (handlePart A rec σ ++ collect (splitPart A rec σ))
def step (A : Index) (rec : Lower A) (σ : Option A.Tail → Bool) : Terms (Exponents A) := by
  classical
  exact if ¬EvenSector σ then [] else
    if A.genus=0 ∧ Fintype.card A.Tail=2 then constantTerms A else
    if A.genus=1 ∧ Fintype.card A.Tail=0 then torusTerms A else
    if 3 ≤ rank A then composite A rec σ else []
abbrev LowerGood (A : Index) (rec : Lower A) :=
  ∀ B h σ, 3 ≤ rank B → EvenSector σ → Good degree (rank B-3) (rec B h σ)
mutual
theorem mergePart_good (A : Index) (rec : Lower A) (ih : LowerGood A rec)
    (σ : Option A.Tail → Bool) (he : EvenSector σ) (hs : 3 ≤ rank A)
    (h03 : ¬(A.genus=0 ∧ Fintype.card A.Tail=2)) (i : A.Tail) :
    Good degree (rank A-3) (mergePart A rec σ i) := by
  have hc := merge_stable A hs h03 i
  have hlt : rank (merge A i) < rank A := by have h := rank_merge A i; omega
  have hg := mergeTerms_good A i (Bool.xor (σ none) (σ (some i)))
    (ih _ hlt _ hc (merge_even σ he i))
  have hr := rank_merge A i
  have hd : rank (merge A i)-3+1 = rank A-3 := by omega
  simpa only [mergePart,hd] using hg
theorem ad:0=0:=rfl
end
mutual
theorem handlePart_good (A : Index) (rec : Lower A) (ih : LowerGood A rec)
    (σ : Option A.Tail → Bool) (he : EvenSector σ) (hs : 3 ≤ rank A)
    (h11 : ¬(A.genus=1 ∧ Fintype.card A.Tail=0)) (hg : 0 < A.genus) :
    Good degree (rank A-3) (handlePart A rec σ) := by
  have hc := handle_stable A hs h11 hg
  have hlt : rank (handle A) < rank A := by have h := rank_handle A hg; omega
  have h0 := handleTerms_good A false (Bool.xor false (σ none))
    (ih _ hlt _ hc (handle_even σ he false))
  have h1 := handleTerms_good A true (Bool.xor true (σ none))
    (ih _ hlt _ hc (handle_even σ he true))
  have hr := rank_handle A hg
  have hd : rank (handle A)-3+2 = rank A-3 := by omega
  rw [handlePart,dif_pos hg]
  simpa only [hd] using h0.append_left h1.toTopBound
theorem ae:0=0:=rfl
end
mutual
theorem handlePart_top (A : Index) (rec : Lower A) (ih : LowerGood A rec)
    (σ : Option A.Tail → Bool) (he : EvenSector σ) (hs : 3 ≤ rank A)
    (h11 : ¬(A.genus=1 ∧ Fintype.card A.Tail=0)) :
    TopBound degree (rank A-3) (handlePart A rec σ) := by
  by_cases hg : 0 < A.genus
  · exact (handlePart_good A rec ih σ he hs h11 hg).toTopBound
  · rw [handlePart,dif_neg hg]
    exact TopBound.nil _ _
theorem af:0=0:=rfl
end
mutual
theorem splitPart_top (A : Index) (rec : Lower A) (ih : LowerGood A rec)
    (σ : Option A.Tail → Bool) (T : Finset A.Tail × Fin (A.genus+1)) :
    TopBound degree (rank A-3) (splitPart A rec σ T) := by
  unfold splitPart
  split_ifs with hl hr
  · have hlt := split_lower A T.1 T.2.val (A.genus-T.2.val) (by omega) hl hr
    have hg := splitTerms_good A T.1 (leftSector σ T.1 none) (rightSector σ T.1 none)
      (ih _ hlt.1 _ hl (left_even σ T.1)) (ih _ hlt.2 _ hr (right_even σ T.1))
    have h := rank_split A T.1 T.2.val (A.genus-T.2.val) (by omega)
    have hd : (rank (left A T.1 T.2.val)-3) + (rank (right A T.1 (A.genus-T.2.val))-3) + 2 =
        rank A-3 := by omega
    simpa only [hd] using hg.toTopBound
  · exact TopBound.nil _ _
  · exact TopBound.nil _ _
theorem ag:0=0:=rfl
end
mutual
theorem composite_good (A : Index) (rec : Lower A) (ih : LowerGood A rec)
    (σ : Option A.Tail → Bool) (he : EvenSector σ) (hs : 3 ≤ rank A)
    (h03 : ¬(A.genus=0 ∧ Fintype.card A.Tail=2))
    (h11 : ¬(A.genus=1 ∧ Fintype.card A.Tail=0)) :
    Good degree (rank A-3) (composite A rec σ) := by
  have hm : ∀ i, Good degree (rank A-3) (mergePart A rec σ i) := mergePart_good A rec ih σ he hs h03
  have hmt := collect_top (fun i => (hm i).toTopBound)
  have hh := handlePart_top A rec ih σ he hs h11
  have hst := collect_top (splitPart_top A rec ih σ)
  unfold composite
  by_cases hnon : Nonempty A.Tail
  · obtain ⟨i⟩ := hnon
    exact (collect_good (fun i => (hm i).toTopBound) ⟨i,hm i⟩).append_left (hh.append hst)
  · have hc : Fintype.card A.Tail = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hnon)
    have hg : 0 < A.genus := by unfold rank at hs; omega
    exact TopBound.append_good_right hmt ((handlePart_good A rec ih σ he hs h11 hg).append_left hst)
theorem ah:0=0:=rfl
end
mutual
theorem step_good (A : Index) (rec : Lower A) (ih : LowerGood A rec)
    (σ : Option A.Tail → Bool) (hs : 3 ≤ rank A) (he : EvenSector σ) :
    Good degree (rank A-3) (step A rec σ) := by
  classical
  rw [step,if_neg (not_not.mpr he)]
  split_ifs with h03 h11
  · have hd : rank A-3 = 0 := by simp [rank,h03.1,h03.2]
    simpa only [hd] using constantTerms_good A
  · have hd : rank A-3 = 1 := by simp [rank,h11.1,h11.2]
    simpa only [hd] using torusTerms_good A
  · exact composite_good A rec ih σ he hs h03 h11
theorem ai:0=0:=rfl
end
def family : (A : Index) → Family A :=
  WellFounded.fix (measure rank).wf step
mutual
theorem family_eq (A : Index) : family A = step A (fun B _ => family B) := by
  exact WellFounded.fix_eq _ _ _
theorem aj:0=0:=rfl
end
mutual
theorem family_good (A : Index) : ∀ σ, 3 ≤ rank A → EvenSector σ →
    Good degree (rank A-3) (family A σ) := by
  induction A using (measure rank).wf.induction with
  | h A ih =>
    intro σ hs he
    rw [family_eq]
    exact step_good A _ (fun B h σ hs he => ih B h σ hs he) σ hs he
theorem ak:0=0:=rfl
end
end
end U4MapPolynomialFamily
namespace U4MapGenericDressing
open PowerSeries U4MapFPSKernel U4MapKernelHeat U4MapKernelGF
noncomputable section
variable {R : Type} [CommRing R] [Algebra ℚ R]
def lift (f : PowerSeries ℚ) : PowerSeries R := PowerSeries.map (algebraMap ℚ R) f
mutual
theorem lift_Z_zero : PowerSeries.constantCoeff (lift (R := R) Z) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff,lift,PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff,Z_zero,map_zero]
theorem aa:0=0:=rfl
end
def substZ : PowerSeries R →+* PowerSeries R := (PowerSeries.substAlgHom
  (a := lift Z) (PowerSeries.HasSubst.of_constantCoeff_zero' lift_Z_zero)).toRingHom
mutual
theorem substZ_apply (f : PowerSeries R) : substZ f = PowerSeries.subst (lift Z) f := by
  exact congrFun (PowerSeries.coe_substAlgHom
    (PowerSeries.HasSubst.of_constantCoeff_zero' (lift_Z_zero (R := R)))) f
theorem ab:0=0:=rfl
end
mutual
theorem substZ_X : substZ (PowerSeries.X : PowerSeries R) = lift Z := by
  rw [substZ_apply]
  exact PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' lift_Z_zero)
theorem ac:0=0:=rfl
end
mutual
theorem substZ_C (c : R) : substZ (PowerSeries.C c) = PowerSeries.C c := by
  rw [substZ_apply,PowerSeries.subst_C]
  rfl
theorem ad:0=0:=rfl
end
def dress (f : PowerSeries R) : PowerSeries R := lift H * substZ f
mutual
theorem substZ_trunc (f : PowerSeries R) (n : ℕ) :
    substZ (PowerSeries.trunc n f : PowerSeries R) =
      ∑ k ∈ Finset.range n, PowerSeries.C (PowerSeries.coeff k f) * (lift Z)^k := by
  rw [substZ_apply,PowerSeries.subst_coe (PowerSeries.HasSubst.of_constantCoeff_zero' lift_Z_zero)]
  change (PowerSeries.trunc n f).eval₂ PowerSeries.C (lift Z) = _
  exact PowerSeries.eval₂_trunc_eq_sum_range (lift Z) PowerSeries.C n f
theorem ae:0=0:=rfl
end
mutual
theorem lift_Z : lift (R := R) Z = PowerSeries.X * lift Disk := by
  simp only [lift,Z,map_mul,PowerSeries.map_X]
theorem af:0=0:=rfl
end
mutual
theorem lifted_F_coeff (n k : ℕ) :
    PowerSeries.coeff n (lift (R := R) H * (lift Z)^k) = algebraMap ℚ R (K n k) := by
  rw [lift,lift,← map_pow,← map_mul,PowerSeries.coeff_map]
  rw [mul_comm H (Z^k)]
  change (algebraMap ℚ R) (PowerSeries.coeff n (F k)) = _
  rw [F_coeff]
theorem ag:0=0:=rfl
end
mutual
theorem coeff_dress (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (dress f) =
      ∑ k ∈ Finset.range (n+1), PowerSeries.coeff k f * algebraMap ℚ R (K n k) := by
  let r : PowerSeries R := PowerSeries.mk (fun i => PowerSeries.coeff (i+(n+1)) f)
  have hf : f = PowerSeries.X^(n+1) * r + (PowerSeries.trunc (n+1) f : PowerSeries R) :=
    PowerSeries.eq_X_pow_mul_shift_add_trunc (n+1) f
  have ht := congrArg (fun g : PowerSeries R => PowerSeries.coeff n (lift H * substZ g)) hf
  rw [map_add substZ,map_mul substZ,map_pow substZ,substZ_X,substZ_trunc,mul_add,map_add] at ht
  have hz : PowerSeries.coeff n (lift H * ((lift Z)^(n+1) * substZ r)) = 0 := by
    have he : lift H * ((lift Z)^(n+1) * substZ r) =
        PowerSeries.X^(n+1) * (lift H * (lift Disk)^(n+1) * substZ r) := by
      rw [lift_Z,mul_pow]
      ring
    rw [he,PowerSeries.coeff_X_pow_mul',if_neg (show ¬n+1 ≤ n by omega)]
  rw [hz,zero_add] at ht
  rw [dress,ht,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have he : lift H * (PowerSeries.C (PowerSeries.coeff k f) * (lift Z)^k) =
      PowerSeries.C (PowerSeries.coeff k f) * (lift H * (lift Z)^k) := by ring
  rw [he,PowerSeries.coeff_C_mul,lifted_F_coeff]
theorem ah:0=0:=rfl
end
end
end U4MapGenericDressing
namespace U4MapDoubleDressing
open PowerSeries U4MapFPSKernel U4MapKernelHeat U4MapDoubleSeries
noncomputable section
def innerSubst : B →+* B := PowerSeries.map U4MapDressingKernel.substZ.toRingHom
def outerSubst : B →+* B := U4MapGenericDressing.substZ
def subst2 : B →+* B := outerSubst.comp innerSubst
def innerDress (F : B) : B := inW H * innerSubst F
def dress2 (F : B) : B := U4MapGenericDressing.dress (innerDress F)
mutual
theorem coeff_innerDress (F : B) (p : ℕ) :
    PowerSeries.coeff p (innerDress F) = U4MapDressingKernel.dress (PowerSeries.coeff p F) := by
  rw [innerDress,inW,PowerSeries.coeff_C_mul,innerSubst,PowerSeries.coeff_map]
  rfl
theorem aa:0=0:=rfl
end
mutual
theorem coeff_dress2 (F : B) (n m : ℕ) :
    coeff2 n m (dress2 F) = ∑ p ∈ Finset.range (n+1), ∑ q ∈ Finset.range (m+1),
      coeff2 p q F * K n p * K m q := by
  rw [coeff2,dress2,U4MapGenericDressing.coeff_dress,map_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [coeff_innerDress]
  change PowerSeries.coeff m (U4MapDressingKernel.dress (PowerSeries.coeff p F) * PowerSeries.C (K n p)) = _
  rw [PowerSeries.coeff_mul_C,U4MapDressingKernel.coeff_dress,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q hq
  change PowerSeries.coeff q (PowerSeries.coeff p F) * K m q * K n p = _
  dsimp only [coeff2]
  ring
theorem ab:0=0:=rfl
end
mutual
theorem innerSubst_inW (f : S) : innerSubst (inW f) = inW (U4MapDressingKernel.substZ f) := by
  simp only [innerSubst,inW,PowerSeries.map_C]
  rfl
theorem ac:0=0:=rfl
end
mutual
theorem innerSubst_inZ (f : S) : innerSubst (inZ f) = inZ f := by
  apply PowerSeries.ext
  intro n
  simp only [innerSubst,inZ,PowerSeries.coeff_map]
  exact U4MapDressingKernel.substZ_C _
theorem ad:0=0:=rfl
end
abbrev outerSubst_inW (f : S) : outerSubst (inW f) = inW f := by
  exact U4MapGenericDressing.substZ_C f
mutual
theorem dress2_factor (F : B) : dress2 F = inZ H * inW H * subst2 F := by
  unfold dress2 U4MapGenericDressing.dress innerDress subst2
  rw [map_mul U4MapGenericDressing.substZ]
  change inZ H * (outerSubst (inW H) * outerSubst (innerSubst F)) = _
  rw [outerSubst_inW]
  simp only [RingHom.comp_apply]
  ring
theorem ae:0=0:=rfl
end
end
end U4MapDoubleDressing
namespace U4MapDoubleDressing
open PowerSeries U4MapFPSKernel U4MapDoubleSeries
noncomputable section
mutual
theorem lift_eq_inZ (f : S) : U4MapGenericDressing.lift (R := S) f = inZ f := by
  apply PowerSeries.ext
  intro n
  rw [U4MapGenericDressing.lift,inZ,PowerSeries.coeff_map,PowerSeries.coeff_map]
  rfl
theorem af:0=0:=rfl
end
mutual
theorem outerSubst_inZ (f : S) : outerSubst (inZ f) = inZ (U4MapDressingKernel.substZ f) := by
  change U4MapGenericDressing.substZ (inZ f) = inZ (U4MapDressingKernel.substZ f)
  rw [U4MapGenericDressing.substZ_apply]
  unfold U4MapDressingKernel.substZ
  rw [PowerSeries.coe_substAlgHom]
  change PowerSeries.subst (U4MapGenericDressing.lift Z) (inZ f) =
    inZ (PowerSeries.subst Z f)
  rw [lift_eq_inZ]
  exact (PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero' Z_zero) f).symm
theorem ag:0=0:=rfl
end
mutual
theorem subst2_inZ (f : S) : subst2 (inZ f) = inZ (U4MapDressingKernel.substZ f) := by
  change outerSubst (innerSubst (inZ f)) = _
  rw [innerSubst_inZ,outerSubst_inZ]
theorem ah:0=0:=rfl
end
mutual
theorem subst2_inW (f : S) : subst2 (inW f) = inW (U4MapDressingKernel.substZ f) := by
  change outerSubst (innerSubst (inW f)) = _
  rw [innerSubst_inW,outerSubst_inW]
theorem ai:0=0:=rfl
end
end
end U4MapDoubleDressing
namespace U4MapKernelSpectral
open PowerSeries U4MapFPSKernel U4MapDressingKernel
noncomputable section
abbrev PS := PowerSeries ℚ
def Jz : PS := substZ U4MapOddSeries.J
mutual
theorem Jz_unit : (1-Z^2)*Jz = 1 := by
  have h := congrArg substZ U4MapOddSeries.J_unit
  simpa only [map_mul,map_sub,map_one,map_pow,substZ_X,Jz] using h
theorem aa:0=0:=rfl
end
mutual
theorem S_identity : U4MapFPSKernel.S * (1+Z^2) = 1-Z^2 := by
  unfold U4MapFPSKernel.S
  have h := Z_quadratic
  linear_combination 2*Z*h
theorem ab:0=0:=rfl
end
mutual
theorem S_ne_zero : U4MapFPSKernel.S ≠ 0 := by
  intro hzero
  have h := S_mul_H
  rw [hzero,zero_mul] at h
  exact zero_ne_one h
theorem ac:0=0:=rfl
end
mutual
theorem H_identity : U4MapFPSKernel.H = (1+Z^2)*Jz := by
  apply mul_left_cancel₀ S_ne_zero
  rw [S_mul_H,← mul_assoc,S_identity,Jz_unit]
theorem ad:0=0:=rfl
end
end
end U4MapKernelSpectral
namespace U4MapDoubleMerge
open PowerSeries U4MapDoubleSeries U4MapDoubleDressing U4MapFPSKernel U4MapDressingKernel
  U4MapKernelSpectral
noncomputable section
def raw (f : U4MapDoubleSeries.S) : U4MapDoubleSeries.S :=
  PowerSeries.X^2*f*U4MapOddSeries.J^2
mutual
theorem raw_zero (f : U4MapDoubleSeries.S) : PowerSeries.coeff 0 (raw f) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff]
  simp [raw]
theorem aa:0=0:=rfl
end
mutual
theorem subst_raw (f : U4MapDoubleSeries.S) : substZ (raw f) = Z^2*substZ f*Jz^2 := by
  rw [raw,map_mul substZ,map_mul substZ,map_pow substZ,map_pow substZ,substZ_X]
  rfl
theorem ab:0=0:=rfl
end
abbrev inZ_X : inZ (PowerSeries.X : U4MapDoubleSeries.S) = z := by simp [inZ,z]
abbrev inW_X : inW (PowerSeries.X : U4MapDoubleSeries.S) = w := rfl
abbrev subst2_z : subst2 z = inZ Z := by rw [← inZ_X,subst2_inZ,substZ_X]
abbrev subst2_w : subst2 w = inW Z := by rw [← inW_X,subst2_inW,substZ_X]
mutual
theorem inZ_Z_zero : PowerSeries.constantCoeff (inZ Z) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff,inZ,PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff,Z_zero,map_zero]
theorem ac:0=0:=rfl
end
mutual
theorem Z_ne_zero : Z ≠ 0 := by
  intro hz
  have h : PowerSeries.coeff 1 Z = 1 := by
    change PowerSeries.coeff (0+1) (PowerSeries.X*Disk) = 1
    rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_zero_eq_constantCoeff]
    exact Disk_zero
  rw [hz,map_zero] at h
  exact zero_ne_one h
theorem ad:0=0:=rfl
end
mutual
theorem changed_difference_ne : inZ Z-inW Z ≠ 0 := by
  intro h
  have hc := congrArg (PowerSeries.constantCoeff : B →+* U4MapDoubleSeries.S) h
  simp only [map_sub,inZ_Z_zero,inW,PowerSeries.constantCoeff_C,map_zero,zero_sub] at hc
  exact Z_ne_zero (neg_eq_zero.mp hc)
theorem ae:0=0:=rfl
end
mutual
theorem changed_geometric_ne : 1-inZ Z*inW Z ≠ 0 := by
  intro h
  have hc := congrArg (PowerSeries.constantCoeff : B →+* U4MapDoubleSeries.S) h
  simp only [map_sub,map_one,map_mul,inZ_Z_zero,zero_mul,sub_zero,map_zero] at hc
  exact one_ne_zero hc
theorem af:0=0:=rfl
end
mutual
theorem merge_transfer (f : U4MapDoubleSeries.S) :
    subst2 (DD (raw f)) + subst2 diag*(inZ (substZ (raw f))-inW (substZ (raw f))) =
      DD (PowerSeries.X^2*(U4MapFPSKernel.H*substZ f)) +
        2*inZ (substZ (raw f))*subst2 diag := by
  let zz := inZ Z
  let ww := inW Z
  let jz := inZ Jz
  let jw := inW Jz
  let az := inZ (substZ f)
  let aw := inW (substZ f)
  let V := DD (PowerSeries.X^2*(U4MapFPSKernel.H*substZ f))
  have hjz : (1-zz^2)*jz=1 := by
    simpa only [map_mul,map_sub,map_one,map_pow] using congrArg inZ Jz_unit
  have hjw : (1-ww^2)*jw=1 := by
    simpa only [map_mul,map_sub,map_one,map_pow] using congrArg inW Jz_unit
  have hx : z*(1+zz^2)=zz := by
    simpa only [map_mul,map_add,map_one,map_pow,inZ_X] using congrArg inZ Z_quadratic.symm
  have hy : w*(1+ww^2)=ww := by
    simpa only [map_mul,map_add,map_one,map_pow,inW_X] using congrArg inW Z_quadratic.symm
  have hrz : inZ (substZ (raw f))=zz^2*az*jz^2 := by
    rw [subst_raw,map_mul inZ,map_mul inZ,map_pow inZ,map_pow inZ]
  have hrw : inW (substZ (raw f))=ww^2*aw*jw^2 := by
    rw [subst_raw,map_mul inW,map_mul inW,map_pow inW,map_pow inW]
  have hdd : (zz-ww)*subst2 (DD (raw f)) = ww*(zz^2*az*jz^2)-zz*(ww^2*aw*jw^2) := by
    have h := congrArg subst2 (DD_difference (raw f) (raw_zero f))
    simpa only [map_mul,map_sub,subst2_z,subst2_w,subst2_inZ,subst2_inW,hrz,hrw] using h
  have hd : (1-zz*ww)*subst2 diag=zz*ww := by
    simpa only [map_mul,map_sub,map_one,subst2_z,subst2_w] using congrArg subst2 diag_geometric
  have hhz : inZ U4MapFPSKernel.H=(1+zz^2)*jz := by
    simpa only [map_mul,map_add,map_one,map_pow] using congrArg inZ H_identity
  have hhw : inW U4MapFPSKernel.H=(1+ww^2)*jw := by
    simpa only [map_mul,map_add,map_one,map_pow] using congrArg inW H_identity
  have hv : (z-w)*V = z*w*(z*(1+zz^2)*jz*az-w*(1+ww^2)*jw*aw) := by
    have hz0 : PowerSeries.coeff 0 (PowerSeries.X^2*(U4MapFPSKernel.H*substZ f))=0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      simp
    have h := DD_difference (PowerSeries.X^2*(U4MapFPSKernel.H*substZ f)) hz0
    simp only [map_mul,map_pow,inZ_X,inW_X,hhz,hhw] at h
    change (z-w)*V = _ at h
    rw [h]
    ring
  have h := U4MapTutteMergeRing.merge_transfer z w zz ww jz jw az aw
    (subst2 (DD (raw f))) (subst2 diag) V changed_difference_ne changed_geometric_ne
    hjz hjw hx hy hdd hd hv
  simpa only [hrz,hrw] using h
theorem ag:0=0:=rfl
end
end
end U4MapDoubleMerge
namespace U4MapCandidateDiagonal
open Equiv U4MapPolynomialTerms U4MapPolynomialColumns U4MapPolynomialIndex
  U4MapPolynomialParity U4MapPolynomialOperators U4MapPolynomialFamily
noncomputable section
variable {I : Type} [Fintype I]
def dilate (L : Terms (I → ℕ)) : Terms (I → ℕ) :=
  L.map (fun t => (t.1 * (4 : ℚ)^(degree t.2),t.2))
mutual
theorem dilate_good {D : ℕ} {L : Terms (I → ℕ)} (hL : Good degree D L) : Good degree D (dilate L) where
  bound t ht := by
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    exact hL.bound s hs
  nonneg t ht hd := by
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    exact mul_nonneg (hL.nonneg s hs hd) (pow_nonneg (by norm_num) _)
  positive := by
    obtain ⟨t,ht,hd,hp⟩ := hL.positive
    exact ⟨(t.1*(4 : ℚ)^(degree t.2),t.2),List.mem_map.mpr ⟨t,ht,rfl⟩,hd,
      mul_pos hp (pow_pos (by norm_num) _)⟩
theorem aa:0=0:=rfl
end
def atIndex (g n : ℕ) : Index := ⟨Fin n,inferInstance,g⟩
def labels (n : ℕ) : Fin (n+1) ≃ Option (Fin n) := finSuccEquiv' 0
def rawTerms (g n : ℕ) : Terms (Fin (n+1) → ℕ) :=
  rename (fun m => m ∘ labels n) (family (atIndex g n) (fun _ => false))
def terms (g n : ℕ) : Terms (Fin (n+1) → ℕ) := dilate (rawTerms g n)
mutual
theorem atIndex_rank (g n : ℕ) : rank (atIndex g n)=3*g+n+1 := by
  dsimp only [rank,atIndex]
  rw [Fintype.card_fin]
theorem ab:0=0:=rfl
end
mutual
theorem terms_good (g n : ℕ) (hs : 3 ≤ 3*g+n+1) :
    Good U4MapMultiAlgebra.deg (3*g+n+1-3) (terms g n) := by
  have he : EvenSector (fun _ : Option (Fin n) => false) := by simp [EvenSector,flag]
  have h := family_good (atIndex g n) (fun _ => false) (by rw [atIndex_rank]; exact hs) he
  have h' := h.rename (e := U4MapMultiAlgebra.deg)
    (fun m => m ∘ labels n) (fun m => (labels n).sum_comp m)
  have hr : Good U4MapMultiAlgebra.deg (3*g+n+1-3) (rawTerms g n) := by
    unfold rawTerms
    convert h' using 1 <;> first | rfl | simp only [atIndex_rank]
  exact dilate_good hr
theorem ac:0=0:=rfl
end
def polynomial (g n : ℕ) : Polynomial ℚ := U4MapTermsDiagonal.finalPoly (terms g n)
mutual
theorem polynomial_degree (g n : ℕ) (hs : 3 ≤ 3*g+n+1) :
    (polynomial g n).natDegree = 3*(g+(n+1)-1) := by
  have h := U4MapTermsDiagonal.finalPoly_degree (terms g n) (terms_good g n hs)
  unfold polynomial
  rw [h]
  omega
theorem ad:0=0:=rfl
end
def modelCount (g n v : ℕ) : ℚ :=
  ∑ k : Fin (n+1) → Fin (v+1), (∏ i, U4MapMultiAlgebra.weight v (k i)) *
    U4MapTermsDiagonal.inputEval (terms g n) (fun i => ((k i).val : ℚ))
abbrev modelCount_factor (g n v : ℕ) :
    modelCount g n v = (catalan v : ℚ)^(n+1) * (polynomial g n).eval (v : ℚ) :=
  U4MapTermsDiagonal.family_catalan _ _
end
end U4MapCandidateDiagonal
namespace U4MapDressingKernel
open PowerSeries U4MapFPSKernel U4MapKernelGF U4MapOddSeries
noncomputable section
mutual
theorem E_subst (f : PowerSeries ℚ) :
    U4MapOddSeries.E (substZ f) = U4MapFPSKernel.H * substZ (U4MapOddSeries.E f) := by
  have hd : PowerSeries.derivative ℚ (substZ f) =
      substZ (PowerSeries.derivative ℚ f) * PowerSeries.derivative ℚ Z := by
    unfold substZ
    rw [PowerSeries.coe_substAlgHom]
    exact PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' Z_zero)
  simp only [U4MapOddSeries.E,Derivation.smul_apply,smul_eq_mul,map_mul substZ,substZ_X,hd]
  calc
    _ = substZ (PowerSeries.derivative ℚ f) * (PowerSeries.X * PowerSeries.derivative ℚ Z) := by ring
    _ = _ := by rw [X_Z_derivative]; ring
theorem ac:0=0:=rfl
end
end
end U4MapDressingKernel
namespace U4MapDoubleDressing
open PowerSeries U4MapFPSKernel U4MapDoubleSeries U4MapOddSeries U4MapKernelHeat
noncomputable section
def innerEuler : B →ₗ[ℚ] B where
  toFun F := PowerSeries.mk (fun n => U4MapOddSeries.E (PowerSeries.coeff n F))
  map_add' F G := by
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_mk,map_add]
  map_smul' c F := by
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_mk,PowerSeries.coeff_smul,E_smul,RingHom.id_apply]
mutual
theorem coeff_innerEuler (F : B) (n : ℕ) :
    PowerSeries.coeff n (innerEuler F) = U4MapOddSeries.E (PowerSeries.coeff n F) := by
  change PowerSeries.coeff n (PowerSeries.mk (fun k : ℕ =>
    U4MapOddSeries.E (PowerSeries.coeff k F)) : B) = _
  rw [PowerSeries.coeff_mk]
theorem aj:0=0:=rfl
end
mutual
theorem innerEuler_inZ (f : U4MapDoubleSeries.S) : innerEuler (inZ f)=0 := by
  apply PowerSeries.ext
  intro n
  rw [coeff_innerEuler,inZ,PowerSeries.coeff_map,E_C,map_zero]
theorem ak:0=0:=rfl
end
mutual
theorem innerEuler_inW (f : U4MapDoubleSeries.S) : innerEuler (inW f)=inW (U4MapOddSeries.E f) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_innerEuler,inW,PowerSeries.coeff_C,PowerSeries.coeff_C]
  split_ifs <;> simp only [map_zero]
theorem al:0=0:=rfl
end
mutual
theorem innerEuler_inZ_mul (c : U4MapDoubleSeries.S) (F : B) :
    innerEuler (inZ c*F)=inZ c*innerEuler F := by
  apply PowerSeries.ext
  intro n
  rw [coeff_innerEuler,PowerSeries.coeff_mul,map_sum,PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [inZ,PowerSeries.coeff_map,E_mul,E_C,zero_mul,zero_add,coeff_innerEuler]
theorem am:0=0:=rfl
end
mutual
theorem innerSubst_Euler (F : B) : innerDress (innerEuler F) = innerEuler (innerSubst F) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_innerDress,coeff_innerEuler,coeff_innerEuler,innerSubst,PowerSeries.coeff_map]
  exact (U4MapDressingKernel.E_subst (PowerSeries.coeff n F)).symm
theorem an:0=0:=rfl
end
def outerDress (F : B) : B := U4MapGenericDressing.dress F
mutual
theorem outerDress_Euler (F : B) : outerDress (innerEuler F)=innerEuler (outerDress F) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_innerEuler]
  change PowerSeries.coeff n (U4MapGenericDressing.dress (innerEuler F)) =
    U4MapOddSeries.E (PowerSeries.coeff n (U4MapGenericDressing.dress F))
  rw [U4MapGenericDressing.coeff_dress,
    U4MapGenericDressing.coeff_dress,map_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [coeff_innerEuler]
  change U4MapOddSeries.E (PowerSeries.coeff p F)*PowerSeries.C (K n p) =
    U4MapOddSeries.E (PowerSeries.coeff p F*PowerSeries.C (K n p))
  rw [E_mul,E_C,mul_zero,add_zero]
theorem ao:0=0:=rfl
end
mutual
theorem outerDress_factor (F : B) : outerDress F=inZ U4MapFPSKernel.H*outerSubst F := by
  unfold outerDress U4MapGenericDressing.dress
  rw [lift_eq_inZ]
  rfl
theorem ap:0=0:=rfl
end
mutual
theorem dress2_Euler (F : B) :
    dress2 (innerEuler F)=inZ U4MapFPSKernel.H*innerEuler (subst2 F) := by
  change outerDress (innerDress (innerEuler F)) = _
  rw [innerSubst_Euler,outerDress_Euler,outerDress_factor,innerEuler_inZ_mul]
  rfl
theorem aq:0=0:=rfl
end
end
end U4MapDoubleDressing
namespace U4MapPolynomialTerms
noncomputable section
variable {I J K : Type}
mutual
theorem eval_rename (L : Terms I) (r : I → J) (f : J → ℚ) :
    eval (rename r L) f = eval L (fun i => f (r i)) := by
  simp only [eval,rename,List.map_map,Function.comp_def]
theorem ba:0=0:=rfl
end
mutual
theorem eval_flatMap (L : List I) (F : I → Terms J) (f : J → ℚ) :
    eval (L.flatMap F) f = (L.map (fun i => eval (F i) f)).sum := by
  induction L with
  | nil => simp [eval]
  | cons i L ih =>
    rw [List.flatMap_cons,eval_append,ih,List.map_cons,List.sum_cons]
theorem bb:0=0:=rfl
end
end
end U4MapPolynomialTerms
namespace U4MapPolynomialEvaluation
open Polynomial U4MapPolynomialTerms U4MapPolynomialColumns U4MapOddCentral U4MapOddSeries
  U4MapMergePower
noncomputable section
variable {I : Type} [Fintype I]
def monomial (m : I → ℕ) (x : I → ℚ) : ℚ := ∏ i, (x i^2)^m i
mutual
theorem monomial_merge (m : Option I → ℕ) (t r : ℕ) (x : Option (Option I) → ℚ) :
    monomial (mergeExponent m t r) x = (x none^2)^(t-r)*(x (some none)^2)^r*
      ∏ i, (x (some (some i))^2)^m (some i) := by
  simp only [monomial,Fintype.prod_option,mergeExponent]
  ring
theorem aa:0=0:=rfl
end
mutual
theorem mergeColumn_eval (e : Bool) (m : Option I → ℕ) (x : Option (Option I) → ℚ) :
    eval (mergeColumn e m) (fun a => monomial a x) =
      mergeEval (innerMap e (Polynomial.X^m none)) (x none^2) (x (some none)^2) *
        ∏ i, (x (some (some i))^2)^m (some i) := by
  rw [mergeColumn,eval_flatMap,range_sum]
  unfold mergeEval
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  simp only [U4MapPolynomialTerms.eval,List.map_map,Function.comp_def]
  rw [range_sum]
  unfold mergePower
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r hr
  rw [monomial_merge]
  ring
theorem ab:0=0:=rfl
end
mutual
theorem monomial_triple (m : Option (Option I) → ℕ) (t : ℕ) (x : Option I → ℚ) :
    monomial (tripleExponent m t) x = (x none^2)^t*
      ∏ i, (x (some i)^2)^m (some (some i)) := by
  simp only [monomial,Fintype.prod_option,tripleExponent]
theorem ac:0=0:=rfl
end
mutual
theorem tripleColumn_eval (e f : Bool) (m : Option (Option I) → ℕ) (x : Option I → ℚ) :
    eval (tripleColumn e f m) (fun a => monomial a x) =
      (1/2)*(tripleMap e f (Polynomial.X^m none) (Polynomial.X^m (some none))).eval (x none^2)*
        ∏ i, (x (some i)^2)^m (some (some i)) := by
  rw [tripleColumn]
  change eval ((rename (tripleExponent m) (ofPolynomial
    (tripleMap e f (Polynomial.X^m none) (Polynomial.X^m (some none))))).map
      (fun t => ((1/2)*t.1,t.2))) (fun a => monomial a x) = _
  rw [eval_scale,eval_rename]
  simp_rw [monomial_triple]
  have he : (fun t => (x none^2)^t*(∏ i, (x (some i)^2)^m (some (some i)))) =
      (fun t => (∏ i, (x (some i)^2)^m (some (some i)))*(x none^2)^t) := by funext t; ring
  rw [he,eval_factor,eval_ofPolynomial]
  ring
theorem ad:0=0:=rfl
end
end
end U4MapPolynomialEvaluation
namespace U4MapDoubleSeries
open PowerSeries
noncomputable section
mutual
theorem coeff2_add (F G : B) (n m : ℕ) : coeff2 n m (F+G)=coeff2 n m F+coeff2 n m G := by
  simp only [coeff2,map_add]
theorem al:0=0:=rfl
end
mutual
theorem coeff2_diag_inZ (F : S) (n m : ℕ) :
    coeff2 n m (diag*inZ F) = if 0 < m ∧ m ≤ n then PowerSeries.coeff (n-m) F else 0 := by
  rw [coeff2,PowerSeries.coeff_mul,map_sum]
  simp only [inZ,PowerSeries.coeff_map,PowerSeries.coeff_mul_C]
  change (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff2 p.1 m diag*PowerSeries.coeff p.2 F) = _
  by_cases hm : 0 < m
  · by_cases hmn : m ≤ n
    · rw [if_pos ⟨hm,hmn⟩,Finset.sum_eq_single (m,n-m)]
      · simp [coeff2_diag,Nat.ne_of_gt hm]
      · intro p hp hne
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        have hpm : p.1 ≠ m := by
          intro h
          have hp2 : p.2=n-m := by omega
          exact hne (Prod.ext h hp2)
        simp [coeff2_diag,hpm]
      · intro hbad
        exact False.elim (hbad (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)))
    · rw [if_neg (by omega)]
      apply Finset.sum_eq_zero
      intro p hp
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hpm : p.1 ≠ m := by omega
      simp [coeff2_diag,hpm]
  · rw [if_neg (by omega)]
    have hm0 : m=0 := by omega
    subst m
    apply Finset.sum_eq_zero
    intro p hp
    simp [coeff2_diag]
theorem am:0=0:=rfl
end
mutual
theorem coeff2_diag_inW (F : S) (n m : ℕ) :
    coeff2 n m (diag*inW F) = if 0 < n ∧ n ≤ m then PowerSeries.coeff (m-n) F else 0 := by
  rw [coeff2,inW,PowerSeries.coeff_mul_C,diag,PowerSeries.coeff_mk]
  by_cases hn : n=0
  · rw [if_pos hn,zero_mul,map_zero,if_neg (by omega)]
  · rw [if_neg hn,PowerSeries.coeff_X_pow_mul']
    by_cases hnm : n ≤ m
    · rw [if_pos hnm,if_pos ⟨Nat.pos_of_ne_zero hn,hnm⟩]
    · rw [if_neg hnm,if_neg (by omega)]
theorem an:0=0:=rfl
end
def signedMerge (F : S) : B := DD F+diag*(inZ F-inW F)
mutual
theorem coeff2_signedMerge (F : S) (hF : PowerSeries.coeff 0 F=0) (n m : ℕ) :
    coeff2 n m (signedMerge F) = if n=0 ∨ m=0 then 0 else
      PowerSeries.coeff (n+m) F +
        (if m ≤ n then PowerSeries.coeff (n-m) F else -PowerSeries.coeff (m-n) F) := by
  rw [signedMerge,mul_sub,coeff2_add,coeff2_sub,coeff2_DD,coeff2_diag_inZ,coeff2_diag_inW]
  by_cases hn : n=0
  · subst n
    simp [hF]
  · by_cases hm : m=0
    · subst m
      simp [hF]
    · by_cases hmn : m ≤ n
      · by_cases hnm : n ≤ m
        · have he : n=m := by omega
          subst m
          simp [hn,hF]
        · simp [hn,hm,hmn,hnm,Nat.pos_of_ne_zero hn,Nat.pos_of_ne_zero hm]
      · have hnm : n ≤ m := by omega
        simp [hn,hm,hmn,hnm,Nat.pos_of_ne_zero hn,Nat.pos_of_ne_zero hm,sub_eq_add_neg]
theorem ao:0=0:=rfl
end
end
end U4MapDoubleSeries
namespace U4MapDoubleMerge
open Polynomial PowerSeries U4MapDoubleSeries U4MapOddCentral U4MapOddSeries
noncomputable section
mutual
theorem coeff_evenSeries_zero (n : ℕ) : PowerSeries.coeff n (evenSeries 0) =
    if n%2=0 then (n : ℚ) else 0 := by
  simp [evenSeries,U4MapOddCentral.B,evenFactor]
theorem ah:0=0:=rfl
end
mutual
theorem coeff_parity_convolution (e : Bool) (P : ℚ[X]) (n : ℕ) :
    PowerSeries.coeff n (seriesMap e P*evenSeries 0) =
      if n%2=(if e then 1 else 0) then paritySum P n else 0 := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => PowerSeries.coeff a (seriesMap e P)*PowerSeries.coeff b (evenSeries 0)) n]
  simp only [coeff_seriesMap,coeff_evenSeries_zero]
  by_cases hn : n%2=(if e then 1 else 0)
  · rw [if_pos hn,paritySum]
    apply Finset.sum_congr rfl
    intro p hp
    have hp' : p≤n := by have h := Finset.mem_range.mp hp; omega
    by_cases hq : (n-p)%2=0
    · have hpmod : p%2=(if e then 1 else 0) := by omega
      simp only [if_pos hq,if_pos hpmod]
      ring
    · simp only [if_neg hq,mul_zero]
  · rw [if_neg hn]
    apply Finset.sum_eq_zero
    intro p hp
    have hp' : p≤n := by have h := Finset.mem_range.mp hp; omega
    by_cases hq : (n-p)%2=0
    · have hpmod : p%2≠(if e then 1 else 0) := by omega
      simp only [if_pos hq,if_neg hpmod,zero_mul]
    · simp only [if_neg hq,mul_zero]
theorem ai:0=0:=rfl
end
mutual
theorem raw_seriesMap (e : Bool) (P : ℚ[X]) :
    raw (seriesMap e P) = PowerSeries.C (1/2 : ℚ)*(seriesMap e P*evenSeries 0) := by
  rw [U4MapOddSeries.evenSeries_zero]
  rw [PowerSeries.smul_eq_C_mul]
  simp only [U4MapOddSeries.u,U4MapOddSeries.A]
  have hc : (PowerSeries.C (1/2 : ℚ) : PowerSeries ℚ)*PowerSeries.C (2 : ℚ)=1 := by
    rw [← map_mul]
    norm_num
  unfold raw
  calc
    _ = 1*(seriesMap e P*PowerSeries.X^2*J^2) := by ring
    _ = (PowerSeries.C (1/2 : ℚ)*PowerSeries.C (2 : ℚ))*(seriesMap e P*PowerSeries.X^2*J^2) := by rw [hc]
    _ = _ := by ring
theorem aj:0=0:=rfl
end
mutual
theorem coeff_raw_seriesMap (e : Bool) (P : ℚ[X]) (n : ℕ) :
    PowerSeries.coeff n (raw (seriesMap e P)) =
      if n%2=(if e then 1 else 0) then (1/2)*paritySum P n else 0 := by
  rw [raw_seriesMap]
  rw [PowerSeries.coeff_C_mul,coeff_parity_convolution]
  split_ifs <;> ring
theorem ak:0=0:=rfl
end
mutual
theorem coeff_signed_merge (e : Bool) (P : ℚ[X]) (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hp : (n+m)%2=(if e then 1 else 0)) :
    coeff2 n m (signedMerge (raw (seriesMap e P))) =
      (n : ℚ)*mergeEval (innerMap e P) ((n : ℚ)^2) ((m : ℚ)^2) := by
  rw [coeff2_signedMerge _ (raw_zero _) n m,if_neg (by omega),coeff_raw_seriesMap,if_pos hp]
  have hs := signed_merge_nat P e n m hp
  have ha := antiMap_merge_identity e P (n : ℚ) (m : ℚ)
  by_cases hmn : m ≤ n
  · have h1 : (n-m)%2=(if e then 1 else 0) := by omega
    rw [if_pos hmn,coeff_raw_seriesMap,if_pos h1]
    rw [if_pos hmn] at hs
    linear_combination (1/2)*hs+(1/2)*ha
  · have h2 : (m-n)%2=(if e then 1 else 0) := by omega
    rw [if_neg hmn,coeff_raw_seriesMap,if_pos h2]
    rw [if_neg hmn] at hs
    linear_combination (1/2)*hs+(1/2)*ha
theorem al:0=0:=rfl
end
end
end U4MapDoubleMerge
namespace U4MapAnnulusKernel
open PowerSeries U4MapDoubleSeries U4MapDoubleDressing U4MapDoubleMerge U4MapFPSKernel
noncomputable section
def annulus : B := inZ H*innerEuler (subst2 diag)
mutual
theorem original_difference_ne : z-w ≠ 0 := by
  intro h
  have hc := congrArg (PowerSeries.constantCoeff : B →+* U4MapDoubleSeries.S) h
  have hz : PowerSeries.constantCoeff z=0 := by simp [z]
  have hw : PowerSeries.constantCoeff w=(PowerSeries.X : U4MapDoubleSeries.S) := by simp [w]
  simp only [map_sub,hz,hw,map_zero,zero_sub] at hc
  exact PowerSeries.X_ne_zero (neg_eq_zero.mp hc)
theorem aa:0=0:=rfl
end
mutual
theorem DD_disk : DD (PowerSeries.X*Z) = subst2 diag := by
  let zz := inZ Z
  let ww := inW Z
  have hx : z*(1+zz^2)=zz := by
    simpa only [map_mul,map_add,map_one,map_pow,inZ_X] using congrArg inZ Z_quadratic.symm
  have hy : w*(1+ww^2)=ww := by
    simpa only [map_mul,map_add,map_one,map_pow,inW_X] using congrArg inW Z_quadratic.symm
  have hd : (1-zz*ww)*subst2 diag=zz*ww := by
    simpa only [map_mul,map_sub,map_one,subst2_z,subst2_w] using congrArg subst2 diag_geometric
  have hp : zz*ww=z*w*((1+zz^2)*(1+ww^2)) := by
    calc
      _ = (z*(1+zz^2))*(w*(1+ww^2)) := congrArg₂ (·*·) hx.symm hy.symm
      _ = _ := by ring
  have he : (z-w)*subst2 diag=z*w*(zz-ww) := by
    apply mul_left_cancel₀ changed_geometric_ne
    calc
      _ = (z-w)*((1-zz*ww)*subst2 diag) := by ring
      _ = (z-w)*(zz*ww) := by rw [hd]
      _ = z*w*((z-w)*(1+zz^2)*(1+ww^2)) := by
        rw [hp]
        ring
      _ = z*w*((zz-ww)*(1-zz*ww)) := by rw [U4MapTutteMergeRing.changed_difference _ _ _ _ hx hy]
      _ = _ := by ring
  apply mul_left_cancel₀ original_difference_ne
  rw [he,DD_difference]
  · simp only [map_mul,inZ_X,inW_X]
    ring
  · simp
theorem ab:0=0:=rfl
end
abbrev annulus_as_dressed : annulus=dress2 (innerEuler diag) := (dress2_Euler diag).symm
mutual
theorem annulus_equation :
    annulus=2*z*inZ Z*annulus+innerEuler (DD (PowerSeries.X^2*Disk)) := by
  have hs : inZ U4MapFPSKernel.S*annulus=innerEuler (DD (PowerSeries.X^2*Disk)) := by
    have hd : (PowerSeries.X : PowerSeries ℚ)^2*Disk=PowerSeries.X*Z := by unfold Z; ring
    rw [annulus,← mul_assoc,← map_mul inZ,S_mul_H,map_one,one_mul,hd,DD_disk]
  have hs' : inZ U4MapFPSKernel.S=1-2*z*inZ Z := by
    simp only [U4MapFPSKernel.S,map_sub,map_one,map_mul,map_ofNat,inZ_X]
  rw [hs'] at hs
  linear_combination hs
theorem ac:0=0:=rfl
end
end
end U4MapAnnulusKernel
namespace U4MapKernelSpectral
open PowerSeries U4MapFPSKernel
noncomputable section
mutual
theorem square_kernel : Z^2*Jz^2=(PowerSeries.X : PowerSeries ℚ)^2*H^2 := by
  rw [H_identity]
  conv_lhs => rw [Z_quadratic]
  ring
theorem ae:0=0:=rfl
end
end
end U4MapKernelSpectral
namespace U4MapDressingKernel
open Polynomial PowerSeries U4MapOddSeries U4MapFPSKernel U4MapKernelSpectral
noncomputable section
mutual
theorem triple_dressing (e f : Bool) (P Q : ℚ[X]) :
    dress (seriesMap (Bool.xor e f) ((1/2 : ℚ) • tripleMap e f P Q)) =
      PowerSeries.X^2*U4MapFPSKernel.H*dress (seriesMap e P)*dress (seriesMap f Q) := by
  rw [map_smul (seriesMap (Bool.xor e f)),PowerSeries.smul_eq_C_mul,triple_series]
  have hev : substZ (evenSeries 0)=PowerSeries.C (2 : ℚ)*Z^2*Jz^2 := by
    rw [evenSeries_zero,PowerSeries.smul_eq_C_mul,map_mul substZ,substZ_C]
    simp only [u,A,map_pow substZ,map_mul substZ,substZ_X]
    unfold Jz
    ring
  have hc : (PowerSeries.C (1/2 : ℚ) : PowerSeries ℚ)*PowerSeries.C (2 : ℚ)=1 := by
    rw [← map_mul]
    norm_num
  unfold dress
  rw [map_mul substZ,map_mul substZ,map_mul substZ,substZ_C,hev]
  calc
    _ = (PowerSeries.C (1/2 : ℚ)*PowerSeries.C (2 : ℚ))*
        (U4MapFPSKernel.H*(Z^2*Jz^2)*substZ (seriesMap e P)*substZ (seriesMap f Q)) := by ring
    _ = _ := by rw [hc,one_mul,square_kernel]; ring
theorem ad:0=0:=rfl
end
end
end U4MapDressingKernel
namespace U4MapDoubleDressing
open PowerSeries U4MapDoubleSeries U4MapDoubleMerge U4MapDressingKernel U4MapKernelSpectral
  U4MapAnnulusKernel U4MapFPSKernel
noncomputable section
mutual
theorem merge_dressing (f : U4MapDoubleSeries.S) :
    dress2 (innerEuler (signedMerge (raw f))) =
      inZ U4MapFPSKernel.H*(innerEuler (DD (PowerSeries.X^2*dress f)) +
        2*z^2*inZ (dress f)*annulus) := by
  have ht : subst2 (signedMerge (raw f))=DD (PowerSeries.X^2*dress f)+
      2*inZ (substZ (raw f))*subst2 diag := by
    unfold signedMerge
    rw [map_add subst2,map_mul subst2,map_sub subst2,subst2_inZ,subst2_inW]
    exact U4MapDoubleMerge.merge_transfer f
  have hr : inZ (substZ (raw f))=z^2*inZ U4MapFPSKernel.H*inZ (dress f) := by
    have hs : substZ (raw f)=PowerSeries.X^2*U4MapFPSKernel.H*dress f := by
      rw [subst_raw]
      calc
        _ = (Z^2*Jz^2)*substZ f := by ring
        _ = _ := by rw [square_kernel]; unfold dress; ring
    rw [hs,map_mul inZ,map_mul inZ,map_pow inZ,inZ_X]
  have h2 : 2*inZ (substZ (raw f))=inZ (2*substZ (raw f)) := by
    rw [map_mul,map_ofNat]
  rw [dress2_Euler,ht,map_add,h2,innerEuler_inZ_mul]
  rw [← h2]
  unfold annulus
  rw [hr]
  ring
theorem ar:0=0:=rfl
end
end
end U4MapDoubleDressing
namespace U4MapPolynomialTerms
noncomputable section
variable {I : Type}
end
end U4MapPolynomialTerms
namespace U4MapPolynomialFamily
open U4MapPolynomialTerms U4MapPolynomialIndex U4MapPolynomialParity U4MapPolynomialOperators
noncomputable section
end
end U4MapPolynomialFamily
namespace U4MapRootSeries
open Polynomial PowerSeries U4MapPolynomialTerms U4MapPolynomialEvaluation U4MapPolynomialColumns
  U4MapOddSeries
noncomputable section
variable {I : Type} [Fintype I]
def point (a : ℚ) (b : I → ℚ) : Option I → ℚ
  | none => a
  | some i => b i
mutual
theorem monomial_point (m : Option I → ℕ) (a : ℚ) (b : I → ℚ) :
    monomial m (point a b)=(a^2)^m none*∏ i, (b i^2)^m (some i) := by
  simp only [U4MapPolynomialEvaluation.monomial,Fintype.prod_option,point]
theorem aa:0=0:=rfl
end
def rootSeries (e : Bool) (L : Terms (Option I → ℕ)) (b : I → ℚ) : PowerSeries ℚ :=
  (L.map (fun t => PowerSeries.C (t.1*(∏ i, (b i^2)^t.2 (some i)))*seriesMap e (Polynomial.X^t.2 none))).sum
mutual
theorem coeff_rootSeries (e : Bool) (L : Terms (Option I → ℕ)) (b : I → ℚ) (n : ℕ) :
    PowerSeries.coeff n (rootSeries e L b) =
      if n%2=(if e then 1 else 0) then (n : ℚ)*eval L (fun m => monomial m (point (n : ℚ) b)) else 0 := by
  induction L with
  | nil => simp [rootSeries,U4MapPolynomialTerms.eval]
  | cons t L ih =>
    change PowerSeries.coeff n
      (PowerSeries.C (t.1*(∏ i, (b i^2)^t.2 (some i)))*seriesMap e (Polynomial.X^t.2 none)+rootSeries e L b)=_
    rw [map_add,PowerSeries.coeff_C_mul,coeff_seriesMap,ih]
    simp only [Polynomial.eval_pow,Polynomial.eval_X]
    by_cases hn : n%2=(if e then 1 else 0)
    · simp only [if_pos hn,U4MapPolynomialTerms.eval,List.map_cons,List.sum_cons,monomial_point]
      ring
    · simp only [if_neg hn,mul_zero,zero_add]
theorem ab:0=0:=rfl
end
mutual
theorem tripleColumn_series (e f : Bool) (m : Option (Option I) → ℕ) (b : I → ℚ) :
    rootSeries (Bool.xor e f) (tripleColumn e f m) b =
      PowerSeries.C ((1/2 : ℚ)*(∏ i, (b i^2)^m (some (some i)))) *
        seriesMap (Bool.xor e f) (tripleMap e f (Polynomial.X^m none) (Polynomial.X^m (some none))) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_rootSeries,PowerSeries.coeff_C_mul,coeff_seriesMap]
  by_cases hn : n%2=(if Bool.xor e f then 1 else 0)
  · rw [if_pos hn,if_pos hn,tripleColumn_eval]
    simp only [point]
    ring
  · simp only [if_neg hn,mul_zero]
theorem ac:0=0:=rfl
end
end
end U4MapRootSeries
namespace U4MapCanonicalBoundary
open Equiv PowerSeries U4MapMarkedBoundary U4MapGenusSeries
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
mutual
theorem headCount_reindex (e : I ≃ J) (n0 : ℕ) (n : J → ℕ) :
    headCount n0 (fun i => n (e i))=headCount n0 n := by
  have h := count_reindex (Equiv.optionCongr e) (consDegree n0 n)
  have hf : (fun i => consDegree n0 n (Equiv.optionCongr e i)) = consDegree n0 (fun i => n (e i)) := by
    funext i
    cases i <;> rfl
  rw [hf,count_cons,count_cons] at h
  exact h
theorem bw:0=0:=rfl
end
def packed (n0 : ℕ) (n : I → ℕ) : Boundary where
  Tail := I
  finiteTail := inferInstance
  decEqTail := inferInstance
  root := n0
  degree := n
def countsPS (n0 : ℕ) (n : I → ℕ) : PowerSeries ℚ := actualPS (packed n0 n)
mutual
theorem countsPS_reindex (e : I ≃ J) (n0 : ℕ) (n : J → ℕ) :
    countsPS n0 (fun i => n (e i))=countsPS n0 n := by
  apply embed4_injective
  rw [countsPS,countsPS,embed_actualPS,embed_actualPS]
  exact headCount_reindex e n0 n
theorem bx:0=0:=rfl
end
abbrev countsPS_actual (B : Boundary) : countsPS B.root B.degree=actualPS B := by
  cases B
  rfl
mutual
theorem countsPS_empty [IsEmpty I] (n0 : ℕ) (n : I → ℕ) :
    countsPS n0 n=countsPS n0 (fun _ : Fin 0 => 0) := by
  have h := countsPS_reindex (Equiv.equivOfIsEmpty I (Fin 0)) n0 (fun _ => 0)
  have hn : n=(fun _ => 0) := by funext i; exact isEmptyElim i
  rw [hn]
  exact h
theorem bz:0=0:=rfl
end
mutual
theorem actualPS_empty (B : Boundary) [IsEmpty B.Tail] :
    actualPS B=countsPS B.root (fun _ : Fin 0 => 0) := by
  rw [← countsPS_actual B]
  exact countsPS_empty B.root B.degree
theorem ca:0=0:=rfl
end
def planar (B : Boundary) : ℚ := PowerSeries.constantCoeff (actualPS B)
mutual
theorem planarSystem : U4MapMarkedBoundary.System (0 : ℚ) planar := by
  have h := actualPSSystem.map (PowerSeries.constantCoeff : PowerSeries ℚ →+* ℚ)
  rw [PowerSeries.constantCoeff_X] at h
  convert h using 1 <;> rfl
theorem cb:0=0:=rfl
end
def discCount (n : ℕ) : ℚ := PowerSeries.constantCoeff (countsPS n (fun _ : Fin 0 => 0))
mutual
theorem planar_empty (B : Boundary) [IsEmpty B.Tail] : planar B=discCount B.root := by
  unfold planar discCount
  rw [actualPS_empty]
theorem cc:0=0:=rfl
end
mutual
theorem discCount_zero : discCount 0=1 := by
  have h := planarSystem.zero (packed 0 (fun _ : Fin 0 => 0)) rfl
  letI : IsEmpty (packed 0 (fun _ : Fin 0 => 0)).Tail := by
    change IsEmpty (Fin 0)
    infer_instance
  have hz : Fintype.card (packed 0 (fun _ : Fin 0 => 0)).Tail=0 :=
    Fintype.card_eq_zero_iff.mpr inferInstance
  rw [if_pos hz] at h
  exact h
theorem cd:0=0:=rfl
end
mutual
theorem discCount_step (n : ℕ) (hn : 0<n) :
    discCount n = ∑ a ∈ Finset.range (n-1), discCount a*discCount (n-a-2) := by
  classical
  have h := planarSystem.step (packed n (fun _ : Fin 0 => 0)) hn
  unfold mergeSource loopSource at h
  dsimp only [packed,left,right,loop] at h
  simp only [Fintype.sum_empty,Nat.cast_zero,zero_add,zero_mul,Finset.sum_const_zero] at h
  simp_rw [planar_empty] at h
  change discCount n = ∑ a ∈ Finset.range (n-1),
    ∑ _ : Finset (Fin 0), discCount a*discCount (n-a-2) at h
  have hsum (c : ℚ) : (∑ _ : Finset (Fin 0), c)=c :=
    Fintype.sum_subsingleton (fun _ : Finset (Fin 0) => c) ∅
  simpa only [hsum] using h
theorem ce:0=0:=rfl
end
def planarDisc : PowerSeries ℚ := PowerSeries.mk discCount
mutual
theorem coeff_planarDisc (n : ℕ) : PowerSeries.coeff n planarDisc=discCount n := by
  rw [planarDisc,PowerSeries.coeff_mk]
theorem cf:0=0:=rfl
end
mutual
theorem planarDisc_equation : planarDisc=1+PowerSeries.X^2*planarDisc^2 := by
  apply PowerSeries.ext
  intro n
  rw [coeff_planarDisc,map_add]
  cases n with
  | zero => simp [discCount_zero]
  | succ n =>
    cases n with
    | zero =>
      have h := discCount_step 1 (by omega)
      norm_num at h ⊢
      rw [PowerSeries.coeff_X_pow_mul',if_neg (by omega)]
      exact h
    | succ n =>
      rw [PowerSeries.coeff_one,if_neg (by omega),zero_add,PowerSeries.coeff_X_pow_mul',
        if_pos (by omega),show n+1+1-2=n by omega,pow_two,PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => PowerSeries.coeff a planarDisc*PowerSeries.coeff b planarDisc) n]
      simp only [coeff_planarDisc]
      rw [discCount_step (n+1+1) (by omega)]
      have hbound : n+1+1-1=n+1 := by omega
      rw [hbound]
      apply Finset.sum_congr rfl
      intro a ha
      have ha' := Finset.mem_range.mp ha
      rw [show n+1+1-a-2=n-a by omega]
theorem cg:0=0:=rfl
end
mutual
theorem planarDisc_eq_Disk : planarDisc=U4MapFPSKernel.Disk := by
  have hne : (1 : PowerSeries ℚ)-PowerSeries.X^2*(planarDisc+U4MapFPSKernel.Disk) ≠ 0 := by
    intro h
    have hc := congrArg (PowerSeries.constantCoeff : PowerSeries ℚ →+* ℚ) h
    norm_num at hc
  have hzero : (planarDisc-U4MapFPSKernel.Disk)*
      (1-PowerSeries.X^2*(planarDisc+U4MapFPSKernel.Disk))=0 := by
    linear_combination planarDisc_equation-U4MapFPSKernel.Disk_quadratic
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hne)
theorem ch:0=0:=rfl
end
end
end U4MapCanonicalBoundary
namespace U4MapCanonicalBoundary
open PowerSeries
noncomputable section
mutual
theorem discCount_even (v : ℕ) : discCount (2*v)=(catalan v : ℚ) := by
  rw [← coeff_planarDisc,planarDisc_eq_Disk,U4MapFPSKernel.Disk,PowerSeries.coeff_expand_mul]
  simp [U4MapFPSKernel.Cat]
theorem ci:0=0:=rfl
end
mutual
theorem literal_disc_count (v : ℕ) (hv : 0<v) :
    (U4MapLiteralDictionary.literalCount 0 v 1 : ℚ)=(catalan v : ℚ) := by
  letI : IsEmpty (uniformBoundary v 0).Tail := by
    change IsEmpty (Fin 0)
    infer_instance
  have hp := actualPS_empty (uniformBoundary v 0)
  have h := actualPS_uniform 0 v 0 hv
  rw [PowerSeries.coeff_zero_eq_constantCoeff,hp] at h
  change discCount (2*v)=(U4MapLiteralDictionary.literalCount 0 v 1 : ℚ) at h
  rw [discCount_even] at h
  exact h.symm
theorem cj:0=0:=rfl
end
end
end U4MapCanonicalBoundary
namespace U4MapMarkedBoundary
noncomputable section
variable {R : Type} [CommSemiring R]
end
end U4MapMarkedBoundary
namespace U4MapCanonicalBoundary
open Equiv PowerSeries U4MapMarkedBoundary U4MapGenusSeries U4MapFPSKernel
noncomputable section
def genusCount (g : ℕ) (B : Boundary) : ℚ := PowerSeries.coeff g (actualPS B)
mutual
theorem genusCount_zero (g : ℕ) (B : Boundary) (h : B.root=0) :
    genusCount g B=if g=0 ∧ Fintype.card B.Tail=0 then 1 else 0 := by
  rw [genusCount,actualPSSystem.zero B h]
  by_cases hc : Fintype.card B.Tail=0
  · rw [if_pos hc]
    simp [PowerSeries.coeff_one,hc]
  · simp [hc]
theorem ck:0=0:=rfl
end
mutual
theorem coeff_X_mul_general (g : ℕ) (F : PowerSeries ℚ) :
    PowerSeries.coeff g (PowerSeries.X*F)=if g=0 then 0 else PowerSeries.coeff (g-1) F := by
  cases g with
  | zero => simp
  | succ g => simp only [Nat.add_sub_cancel,PowerSeries.coeff_succ_X_mul,
      Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,ite_false]
theorem cl:0=0:=rfl
end
mutual
theorem coeff_mul_range (g : ℕ) (F G : PowerSeries ℚ) :
    PowerSeries.coeff g (F*G)=∑ h ∈ Finset.range (g+1),
      PowerSeries.coeff h F*PowerSeries.coeff (g-h) G := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => PowerSeries.coeff a F*PowerSeries.coeff b G) g]
theorem cm:0=0:=rfl
end
mutual
theorem genusCount_step (g : ℕ) (B : Boundary) (h : 0 < B.root) :
    genusCount g B = (∑ i : B.Tail, (B.degree i : ℚ)*genusCount g (merge B i)) +
      ∑ a ∈ Finset.range (B.root-1),
        ((if g=0 then 0 else genusCount (g-1) (loop B a)) +
          ∑ S : Finset B.Tail, ∑ h ∈ Finset.range (g+1),
            genusCount h (left B S a)*genusCount (g-h) (right B S (B.root-a-2))) := by
  have ht := congrArg (PowerSeries.coeff g) (actualPSSystem.step B h)
  simp only [mergeSource,loopSource,map_add,map_sum] at ht
  simp only [coeff_nat_mul,coeff_X_mul_general] at ht
  simp only [coeff_mul_range] at ht
  exact ht
theorem cn:0=0:=rfl
end
end
end U4MapCanonicalBoundary
namespace U4MapDoubleDressing
open PowerSeries U4MapDoubleSeries
noncomputable section
def slice (m : ℕ) : B →ₗ[ℚ] U4MapDoubleSeries.S where
  toFun F := PowerSeries.mk (fun n => coeff2 n m F)
  map_add' F G := by ext n; simp [coeff2]
  map_smul' c F := by ext n; simp [coeff2,PowerSeries.coeff_smul]
mutual
theorem coeff_slice (m n : ℕ) (F : B) :
    PowerSeries.coeff n (slice m F)=coeff2 n m F := by
  change PowerSeries.coeff n (PowerSeries.mk (fun k => coeff2 k m F))=_
  rw [PowerSeries.coeff_mk]
theorem as:0=0:=rfl
end
mutual
theorem slice_inZ_mul (m : ℕ) (f : U4MapDoubleSeries.S) (F : B) :
    slice m (inZ f*F)=f*slice m F := by
  apply PowerSeries.ext
  intro n
  rw [coeff_slice,PowerSeries.coeff_mul]
  change PowerSeries.coeff m (PowerSeries.coeff n (inZ f*F))=_
  rw [PowerSeries.coeff_mul,map_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [inZ,PowerSeries.coeff_map,PowerSeries.coeff_C_mul,coeff_slice]
  rfl
theorem au:0=0:=rfl
end
mutual
theorem coeff2_innerEuler (F : B) (n m : ℕ) :
    coeff2 n m (innerEuler F)=(m : ℚ)*coeff2 n m F := by
  rw [coeff2,coeff_innerEuler,U4MapOddSeries.coeff_E]
  rfl
theorem av:0=0:=rfl
end
def diagonal : B →ₗ[ℚ] U4MapDoubleSeries.S where
  toFun F := PowerSeries.mk (fun n => ∑ a ∈ Finset.range (n+1),coeff2 a (n-a) F)
  map_add' F G := by
    ext n
    simp only [PowerSeries.coeff_mk,coeff2,map_add,Finset.sum_add_distrib]
  map_smul' c F := by
    ext n
    simp only [PowerSeries.coeff_mk,coeff2,PowerSeries.coeff_smul,RingHom.id_apply]
    rw [Finset.smul_sum]
mutual
theorem coeff_diagonal (F : B) (n : ℕ) :
    PowerSeries.coeff n (diagonal F)=∑ a ∈ Finset.range (n+1),coeff2 a (n-a) F := by
  change PowerSeries.coeff n (PowerSeries.mk (fun k => ∑ a ∈ Finset.range (k+1),coeff2 a (k-a) F))=_
  rw [PowerSeries.coeff_mk]
theorem ax:0=0:=rfl
end
mutual
theorem diagonal_tensor (F G : U4MapDoubleSeries.S) : diagonal (inZ F*inW G)=F*G := by
  apply PowerSeries.ext
  intro n
  rw [coeff_diagonal,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a F*PowerSeries.coeff b G) n]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [coeff2,inW,PowerSeries.coeff_mul_C,inZ,PowerSeries.coeff_map,
    PowerSeries.coeff_C_mul]
theorem ay:0=0:=rfl
end
end
end U4MapDoubleDressing
namespace U4MapActualRootSeries
open Equiv PowerSeries U4MapMarkedBoundary U4MapCanonicalBoundary U4MapDoubleSeries
  U4MapDoubleDressing U4MapFPSKernel
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
def boundary (n0 : ℕ) (n : I → ℕ) : Boundary :=
  ⟨I,inferInstance,inferInstance,n0,n⟩
def countAt (g n0 : ℕ) (n : I → ℕ) : ℚ := genusCount g (boundary n0 n)
def series (g : ℕ) (n : I → ℕ) : U4MapDoubleSeries.S := PowerSeries.mk (fun n0 => countAt g n0 n)
mutual
theorem coeff_series (g : ℕ) (n : I → ℕ) (n0 : ℕ) :
    PowerSeries.coeff n0 (series g n)=countAt g n0 n := by rw [series,PowerSeries.coeff_mk]
theorem aa:0=0:=rfl
end
abbrev at_zero (g : ℕ) (n : I → ℕ) :
    countAt g 0 n=if g=0 ∧ Fintype.card I=0 then 1 else 0 := genusCount_zero g _ rfl
def pairSeries (g : ℕ) (n : I → ℕ) : B :=
  PowerSeries.mk (fun a => PowerSeries.mk (fun b => countAt g a (consDegree b n)))
mutual
theorem coeff2_pairSeries (g a b : ℕ) (n : I → ℕ) :
    coeff2 a b (pairSeries g n)=countAt g a (consDegree b n) := by
  simp only [coeff2,pairSeries,PowerSeries.coeff_mk]
theorem ab:0=0:=rfl
end
def mergeSeries (g : ℕ) (n : I → ℕ) (i : I) : U4MapDoubleSeries.S :=
  slice (n i) (innerEuler (DD (PowerSeries.X^2*series g (fun j : {j : I // j ≠ i} => n j.val))))
mutual
theorem coeff_mergeSeries (g : ℕ) (n : I → ℕ) (i : I) (n0 : ℕ) :
    PowerSeries.coeff n0 (mergeSeries g n i)=if n0=0 then 0 else
      (n i : ℚ)*countAt g (n0+n i-2) (fun j : {j : I // j ≠ i} => n j.val) := by
  rw [mergeSeries,coeff_slice,coeff2_innerEuler,coeff2_DD]
  by_cases hn : n0=0
  · simp [hn]
  · rw [if_neg hn]
    by_cases hi : n i=0
    · simp [hi]
    · rw [if_neg (by omega),PowerSeries.coeff_X_pow_mul',if_pos (by omega),coeff_series]
theorem ac:0=0:=rfl
end
def splitSeries (g : ℕ) (n : I → ℕ) : U4MapDoubleSeries.S :=
  ∑ S : Finset I, ∑ h ∈ Finset.range (g+1),
    series h (fun i : S => n i.val)*series (g-h) (fun i : {i : I // i ∉ S} => n i.val)
def handleSeries (g : ℕ) (n : I → ℕ) : U4MapDoubleSeries.S :=
  if g=0 then 0 else diagonal (pairSeries (g-1) n)
mutual
theorem coeff_loopSeries (g : ℕ) (n : I → ℕ) (N : ℕ) :
    PowerSeries.coeff N (handleSeries g n+splitSeries g n)=
      ∑ a ∈ Finset.range (N+1), ((if g=0 then 0 else countAt (g-1) a (consDegree (N-a) n))+
        ∑ S : Finset I, ∑ h ∈ Finset.range (g+1),
          countAt h a (fun i : S => n i.val)*countAt (g-h) (N-a) (fun i : {i : I // i ∉ S} => n i.val)) := by
  classical
  rw [map_add,Finset.sum_add_distrib]
  apply congrArg₂ (·+·)
  · unfold handleSeries
    split_ifs with hg
    · simp
    · rw [coeff_diagonal]
      simp only [coeff2_pairSeries]
  · simp only [splitSeries,map_sum,coeff_mul_range,coeff_series]
    calc
      _ = ∑ S : Finset I, ∑ a ∈ Finset.range (N+1), ∑ h ∈ Finset.range (g+1),
          countAt h a (fun i : S => n i.val)*countAt (g-h) (N-a) (fun i : {i : I // i ∉ S} => n i.val) := by
        apply Finset.sum_congr rfl
        intro S hS
        rw [Finset.sum_comm]
      _ = _ := by rw [Finset.sum_comm]
theorem ad:0=0:=rfl
end
mutual
theorem series_equation (g : ℕ) (n : I → ℕ) :
    series g n = (if g=0 ∧ Fintype.card I=0 then 1 else 0) +
      (∑ i : I, mergeSeries g n i) + PowerSeries.X^2*(handleSeries g n+splitSeries g n) := by
  apply PowerSeries.ext
  intro N
  simp only [coeff_series,map_add,map_sum,coeff_mergeSeries]
  cases N with
  | zero => simp [at_zero,PowerSeries.coeff_X_pow_mul']
  | succ N =>
    have hδ : PowerSeries.coeff (N+1)
        (if g=0 ∧ Fintype.card I=0 then (1 : U4MapDoubleSeries.S) else 0)=0 := by
      split_ifs <;> simp
    rw [hδ,zero_add]
    cases N with
    | zero =>
      rw [PowerSeries.coeff_X_pow_mul',if_neg (by omega),add_zero]
      have h := genusCount_step g (boundary 1 n) (by change 0 < (1 : ℕ); omega)
      simp only [countAt,boundary,merge,Finset.range_zero,Finset.sum_empty,Nat.sub_self,
        add_zero,Nat.zero_add,Nat.one_ne_zero,ite_false] at h ⊢
      convert h using 1 <;> rfl
    | succ N =>
      rw [PowerSeries.coeff_X_pow_mul',if_pos (by omega),
        show N+1+1-2=N by omega,coeff_loopSeries]
      simp only [Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,ite_false]
      have h := genusCount_step g (boundary (N+1+1) n) (by change 0 < N+1+1; omega)
      change countAt g (N+1+1) n = _ at h
      dsimp only [boundary] at h
      rw [show N+1+1-1=N+1 by omega] at h
      convert h using 1
      apply congrArg₂ (·+·)
      · rfl
      · apply Finset.sum_congr rfl
        intro a ha
        have ha' := Finset.mem_range.mp ha
        have hb : N+1+1-a-2=N-a := by omega
        simp only [countAt,boundary,loop,left,right,hb]
        apply congrArg₂ (·+·)
        · by_cases hg : g=0
          · simp only [if_pos hg]
          · simp only [if_neg hg]
            apply congrArg (genusCount (g-1))
            congr 1
            funext i
            cases i <;> rfl
        · rfl
theorem ae:0=0:=rfl
end
mutual
theorem catalan_linear_solve (F R : U4MapDoubleSeries.S)
    (h : F=2*PowerSeries.X^2*Disk*F+R) : F=U4MapFPSKernel.H*R := by
  have he : U4MapFPSKernel.S*F=R := by
    unfold U4MapFPSKernel.S Z
    linear_combination h
  calc
    F=1*F := by ring
    _=(U4MapFPSKernel.S*U4MapFPSKernel.H)*F := by rw [S_mul_H]
    _=U4MapFPSKernel.H*(U4MapFPSKernel.S*F) := by ring
    _=_ := by rw [he]
theorem af:0=0:=rfl
end
end
end U4MapActualRootSeries
namespace U4MapActualRootSeries
open Equiv PowerSeries U4MapMarkedBoundary U4MapCanonicalBoundary U4MapDoubleSeries
  U4MapDoubleDressing U4MapFPSKernel U4MapGenusSeries U4MapAnnulusKernel
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
mutual
theorem countAt_reindex (e : I ≃ J) (g n0 : ℕ) (n : J → ℕ) :
    countAt g n0 (fun i => n (e i))=countAt g n0 n := by
  apply congrArg (PowerSeries.coeff g)
  apply embed4_injective
  rw [embed_actualPS,embed_actualPS]
  exact headCount_reindex e n0 n
theorem ag:0=0:=rfl
end
mutual
theorem series_reindex (e : I ≃ J) (g : ℕ) (n : J → ℕ) :
    series g (fun i => n (e i))=series g n := by
  apply PowerSeries.ext
  intro n0
  rw [coeff_series,coeff_series]
  exact countAt_reindex e g n0 n
theorem ah:0=0:=rfl
end
mutual
theorem series_empty [IsEmpty I] (g : ℕ) (n : I → ℕ) :
    series g n=series g (fun _ : Fin 0 => 0) := by
  have h := series_reindex (Equiv.equivOfIsEmpty I (Fin 0)) g (fun _ => 0)
  have hn : n=(fun _ => 0) := by funext i;exact isEmptyElim i
  rw [hn]
  exact h
theorem ai:0=0:=rfl
end
mutual
theorem series_planar_empty [IsEmpty I] (n : I → ℕ) : series 0 n=Disk := by
  rw [series_empty 0 n]
  apply PowerSeries.ext
  intro n0
  rw [coeff_series,← planarDisc_eq_Disk,coeff_planarDisc]
  change PowerSeries.coeff 0 (actualPS (boundary n0 (fun _ : Fin 0 => 0)))=discCount n0
  rw [PowerSeries.coeff_zero_eq_constantCoeff]
  rfl
theorem aj:0=0:=rfl
end
mutual
theorem sum_finsets_one {R : Type} [AddCommMonoid R] (F : Finset (Fin 1) → R) :
    ∑ S, F S=F ∅+F Finset.univ := by
  classical
  have h : (Finset.univ : Finset (Finset (Fin 1)))={∅,Finset.univ} := by
    ext S
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    by_cases hz : (0 : Fin 1) ∈ S
    · right
      ext i
      have hi : i=(0 : Fin 1) := Subsingleton.elim _ _
      simp [hi,hz]
    · left
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i
      have hi : i=(0 : Fin 1) := Subsingleton.elim _ _
      simpa only [hi] using hz
  rw [h,Finset.sum_pair (by decide)]
theorem ak:0=0:=rfl
end
mutual
theorem splitSeries_annulus (m : ℕ) :
    splitSeries 0 (fun _ : Fin 1 => m)=2*Disk*series 0 (fun _ : Fin 1 => m) := by
  classical
  letI : IsEmpty (∅ : Finset (Fin 1)) :=
    ⟨fun i => Finset.notMem_empty i.val i.2⟩
  letI : IsEmpty {i : Fin 1 // i ∉ (Finset.univ : Finset (Fin 1))} :=
    ⟨fun i => i.2 (Finset.mem_univ i.val)⟩
  have h1 : series 0 (fun _ : {i : Fin 1 // i ∉ (∅ : Finset (Fin 1))} => m)=
      series 0 (fun _ : Fin 1 => m) :=
    series_reindex (Equiv.subtypeUnivEquiv (fun i => Finset.notMem_empty i)) 0 (fun _ => m)
  have h2 : series 0 (fun _ : (Finset.univ : Finset (Fin 1)) => m)=
      series 0 (fun _ : Fin 1 => m) :=
    series_reindex (Equiv.subtypeUnivEquiv (fun i => Finset.mem_univ i)) 0 (fun _ => m)
  rw [splitSeries,sum_finsets_one]
  simp only [Nat.zero_add,Finset.sum_range_one,Nat.sub_self]
  rw [h1,h2,series_planar_empty (fun _ : (∅ : Finset (Fin 1)) => m),
    series_planar_empty (fun _ : {i : Fin 1 // i ∉ (Finset.univ : Finset (Fin 1))} => m)]
  ring
theorem al:0=0:=rfl
end
mutual
theorem mergeSeries_annulus (m : ℕ) :
    (∑ i : Fin 1, mergeSeries 0 (fun _ => m) i)=
      slice m (innerEuler (DD (PowerSeries.X^2*Disk))) := by
  letI : IsEmpty {j : Fin 1 // j ≠ 0} :=
    ⟨fun j => j.2 (Subsingleton.elim _ _)⟩
  rw [Fintype.sum_unique]
  change slice m (innerEuler (DD (PowerSeries.X^2*
    series 0 (fun _ : {j : Fin 1 // j ≠ 0} => m))))=_
  rw [series_planar_empty]
theorem am:0=0:=rfl
end
mutual
theorem annulus_slice_equation (m : ℕ) :
    slice m annulus=2*PowerSeries.X^2*Disk*slice m annulus+
      slice m (innerEuler (DD (PowerSeries.X^2*Disk))) := by
  have h := congrArg (slice m) annulus_equation
  have hf : 2*z*inZ Z*annulus=inZ (2*PowerSeries.X^2*Disk)*annulus := by
    simp only [map_mul inZ,map_pow inZ,map_ofNat,U4MapDoubleMerge.inZ_X,Z]
    ring
  rw [hf,map_add,slice_inZ_mul] at h
  exact h
theorem an:0=0:=rfl
end
mutual
theorem series_planar_annulus (m : ℕ) :
    series 0 (fun _ : Fin 1 => m)=slice m annulus := by
  have h := series_equation 0 (fun _ : Fin 1 => m)
  have hc : ¬((0 : ℕ)=0 ∧ Fintype.card (Fin 1)=0) := by simp
  rw [if_neg hc,zero_add,mergeSeries_annulus,handleSeries,if_pos rfl,zero_add,
    splitSeries_annulus] at h
  have h' : series 0 (fun _ : Fin 1 => m)=2*PowerSeries.X^2*Disk*
      series 0 (fun _ : Fin 1 => m)+slice m (innerEuler (DD (PowerSeries.X^2*Disk))) := by
    linear_combination h
  rw [catalan_linear_solve _ _ h',catalan_linear_solve _ _ (annulus_slice_equation m)]
theorem ao:0=0:=rfl
end
end
end U4MapActualRootSeries
namespace U4MapDressingKernel
open PowerSeries
noncomputable section
abbrev dress_zero : dress 0=0 := by simp [dress]
mutual
theorem dress_add (F G : PowerSeries ℚ) : dress (F+G)=dress F+dress G := by
  simp only [dress,map_add,mul_add]
theorem ae:0=0:=rfl
end
mutual
theorem dress_C_mul (c : ℚ) (F : PowerSeries ℚ) :
    dress (PowerSeries.C c*F)=PowerSeries.C c*dress F := by
  unfold dress
  rw [map_mul substZ,substZ_C]
  ring
theorem af:0=0:=rfl
end
end
end U4MapDressingKernel
namespace U4MapRootSeries
open Polynomial PowerSeries U4MapPolynomialTerms U4MapPolynomialColumns U4MapOddSeries
  U4MapDressingKernel U4MapFPSKernel
noncomputable section
variable {I : Type} [Fintype I]
abbrev rootSeries_nil (e : Bool) (b : I → ℚ) : rootSeries e [] b=0 := rfl
mutual
theorem rootSeries_append (e : Bool) (L M : Terms (Option I → ℕ)) (b : I → ℚ) :
    rootSeries e (L++M) b=rootSeries e L b+rootSeries e M b := by
  simp only [rootSeries,List.map_append,List.sum_append]
theorem ad:0=0:=rfl
end
mutual
theorem rootSeries_scale (e : Bool) (c : ℚ) (L : Terms (Option I → ℕ)) (b : I → ℚ) :
    rootSeries e (scale c L) b=PowerSeries.C c*rootSeries e L b := by
  induction L with
  | nil => simp [scale,rootSeries]
  | cons t L ih =>
    change PowerSeries.C ((c*t.1)*(∏ i,(b i^2)^t.2 (some i)))*seriesMap e (Polynomial.X^t.2 none)+
      rootSeries e (scale c L) b=PowerSeries.C c*(
        PowerSeries.C (t.1*(∏ i,(b i^2)^t.2 (some i)))*seriesMap e (Polynomial.X^t.2 none)+rootSeries e L b)
    rw [ih]
    have hc : PowerSeries.C ((c*t.1)*(∏ i,(b i^2)^t.2 (some i)))=
        PowerSeries.C c*PowerSeries.C (t.1*(∏ i,(b i^2)^t.2 (some i))) := by
      rw [← map_mul]
      congr 1
      ring
    rw [hc]
    ring
theorem ae:0=0:=rfl
end
mutual
theorem dressed_tripleColumn (e f : Bool) (m : Option (Option I) → ℕ) (b : I → ℚ) :
    dress (rootSeries (Bool.xor e f) (tripleColumn e f m) b)=
      PowerSeries.X^2*U4MapFPSKernel.H*PowerSeries.C (∏ i,(b i^2)^m (some (some i)))*
        dress (seriesMap e (Polynomial.X^m none))*dress (seriesMap f (Polynomial.X^m (some none))) := by
  rw [tripleColumn_series]
  have h : PowerSeries.C ((1/2 : ℚ)*(∏ i,(b i^2)^m (some (some i))))*
        seriesMap (Bool.xor e f) (tripleMap e f (Polynomial.X^m none) (Polynomial.X^m (some none)))=
      PowerSeries.C (∏ i,(b i^2)^m (some (some i)))*
        seriesMap (Bool.xor e f) ((1/2 : ℚ) • tripleMap e f
          (Polynomial.X^m none) (Polynomial.X^m (some none))) := by
    rw [map_smul (seriesMap (Bool.xor e f)),PowerSeries.smul_eq_C_mul,map_mul]
    ring
  rw [h,dress_C_mul,triple_dressing]
  ring
theorem af:0=0:=rfl
end
def pairDressed (e f : Bool) (L : Terms (Option (Option I) → ℕ)) (b : I → ℚ) :
    U4MapDoubleSeries.B :=
  (L.map (fun t => U4MapDoubleSeries.inZ
      (PowerSeries.C (t.1*(∏ i,(b i^2)^t.2 (some (some i))))*
        dress (seriesMap e (Polynomial.X^t.2 none))) *
      U4MapDoubleSeries.inW (dress (seriesMap f (Polynomial.X^t.2 (some none)))))).sum
def pairDiagonal (e f : Bool) (L : Terms (Option (Option I) → ℕ)) (b : I → ℚ) :
    PowerSeries ℚ :=
  (L.map (fun t => PowerSeries.C (t.1*(∏ i,(b i^2)^t.2 (some (some i))))*
    dress (seriesMap e (Polynomial.X^t.2 none))*dress (seriesMap f (Polynomial.X^t.2 (some none))))).sum
mutual
theorem pairDiagonal_eq (e f : Bool) (L : Terms (Option (Option I) → ℕ)) (b : I → ℚ) :
    pairDiagonal e f L b=U4MapDoubleDressing.diagonal (pairDressed e f L b) := by
  induction L with
  | nil => simp [pairDressed,pairDiagonal]
  | cons t L ih =>
    change _+pairDiagonal e f L b=U4MapDoubleDressing.diagonal (_+pairDressed e f L b)
    rw [map_add,U4MapDoubleDressing.diagonal_tensor,← ih]
theorem ag:0=0:=rfl
end
mutual
theorem dressed_bind_triple (e f : Bool) (L : Terms (Option (Option I) → ℕ)) (b : I → ℚ) :
    dress (rootSeries (Bool.xor e f) (U4MapPolynomialTerms.bind L (tripleColumn e f)) b)=
      PowerSeries.X^2*U4MapFPSKernel.H*pairDiagonal e f L b := by
  induction L with
  | nil => simp [U4MapPolynomialTerms.bind,rootSeries,dress_zero,pairDiagonal]
  | cons t L ih =>
    change dress (rootSeries (Bool.xor e f) (scale t.1 (tripleColumn e f t.2)++U4MapPolynomialTerms.bind L (tripleColumn e f)) b)=_
    rw [rootSeries_append,rootSeries_scale,dress_add,dress_C_mul,dressed_tripleColumn,ih]
    change _ = PowerSeries.X^2*U4MapFPSKernel.H*(PowerSeries.C
      (t.1*(∏ i,(b i^2)^t.2 (some (some i))))*dress (seriesMap e (Polynomial.X^t.2 none))*
        dress (seriesMap f (Polynomial.X^t.2 (some none)))+pairDiagonal e f L b)
    rw [map_mul]
    ring
theorem ah:0=0:=rfl
end
end
end U4MapRootSeries
namespace U4MapStableBaseSeries
open Polynomial PowerSeries U4MapOddSeries U4MapOddCentral U4MapDressingKernel
  U4MapFPSKernel U4MapKernelSpectral U4MapPolynomialTerms U4MapPolynomialOperators
  U4MapPolynomialIndex U4MapPolynomialFamily U4MapPolynomialParity U4MapRootSeries
noncomputable section
mutual
theorem torus_raw (A : Index) [IsEmpty A.Tail] (b : A.Tail → ℚ) :
    rootSeries false (torusTerms A) b=(1/48 : ℚ) • evenSeries 1 := by
  apply PowerSeries.ext
  intro n
  rw [coeff_rootSeries,PowerSeries.coeff_smul]
  by_cases hn : n%2=0
  · simp [hn,torusTerms,U4MapPolynomialTerms.eval,monomial_point,
      rootExponent,evenSeries,B,evenFactor]
    ring
  · simp [hn,evenSeries]
theorem aa:0=0:=rfl
end
mutual
theorem dressed_torus_raw :
    dress ((1/48 : ℚ) • evenSeries 1)=PowerSeries.X^4*U4MapFPSKernel.H^5 := by
  have hc : (1/48 : ℚ)*evenWeight 1=1 := by norm_num [evenWeight]
  rw [evenSeries_closed,smul_smul,hc,one_smul]
  unfold dress u A
  rw [map_pow substZ,map_mul substZ,substZ_X]
  change U4MapFPSKernel.H*(Z*Jz)^4=PowerSeries.X^4*U4MapFPSKernel.H^5
  have h := congrArg (fun F : PowerSeries ℚ => F^2) square_kernel
  linear_combination U4MapFPSKernel.H*h
theorem ab:0=0:=rfl
end
mutual
theorem family_torus (A : Index) (hg : A.genus=1) (hc : Fintype.card A.Tail=0)
    (σ : Option A.Tail → Bool) (he : EvenSector σ) : family A σ=torusTerms A := by
  classical
  rw [family_eq,step,if_neg (not_not.mpr he),if_neg (by omega),if_pos ⟨hg,hc⟩]
theorem ac:0=0:=rfl
end
mutual
theorem dressed_torus (A : Index) (hg : A.genus=1) (hc : Fintype.card A.Tail=0)
    (b : A.Tail → ℚ) :
    dress (rootSeries false (family A (fun _ => false)) b)=PowerSeries.X^4*U4MapFPSKernel.H^5 := by
  letI : IsEmpty A.Tail := Fintype.card_eq_zero_iff.mp hc
  have he : EvenSector (fun _ : Option A.Tail => false) := by simp [EvenSector,flag]
  rw [family_torus A hg hc _ he,torus_raw,dressed_torus_raw]
theorem ad:0=0:=rfl
end
mutual
theorem seriesMap_even_one : seriesMap false (1 : ℚ[X])=evenSeries 0 := by
  simpa [parityFactor,evenFactor] using seriesMap_basis false 0
theorem ae:0=0:=rfl
end
mutual
theorem seriesMap_odd_one : seriesMap true (1 : ℚ[X])=oddSeries 0 := by
  simpa [parityFactor,oddFactor] using seriesMap_basis true 0
theorem af:0=0:=rfl
end
mutual
theorem dressed_even_one : dress (seriesMap false (1 : ℚ[X]))=
    2*PowerSeries.X^2*U4MapFPSKernel.H^3 := by
  rw [seriesMap_even_one,evenSeries_zero,PowerSeries.smul_eq_C_mul,dress_C_mul]
  unfold dress u A
  rw [map_pow substZ,map_mul substZ,substZ_X]
  change PowerSeries.C (2 : ℚ)*(U4MapFPSKernel.H*(Z*Jz)^2)=_
  rw [mul_pow,square_kernel]
  simp only [map_ofNat]
  ring
theorem ag:0=0:=rfl
end
mutual
theorem dressed_odd_one : dress (seriesMap true (1 : ℚ[X]))=
    PowerSeries.X*U4MapFPSKernel.H^3 := by
  rw [seriesMap_odd_one,oddSeries_zero]
  unfold dress v u A U4MapOddSeries.H
  simp only [pow_one,map_mul substZ,map_add substZ,map_pow substZ,map_one substZ,substZ_X]
  change U4MapFPSKernel.H*(Z*Jz*((1+Z^2)*Jz))=_
  rw [← H_identity]
  calc
    _=Z*Jz*U4MapFPSKernel.H^2 := by ring
    _=PowerSeries.X*((1+Z^2)*Jz)*U4MapFPSKernel.H^2 := by
      linear_combination Jz*U4MapFPSKernel.H^2*Z_quadratic
    _=_ := by rw [← H_identity];ring
theorem ah:0=0:=rfl
end
end
end U4MapStableBaseSeries
namespace U4MapDoubleDressing
open PowerSeries U4MapDoubleSeries
noncomputable section
def diagonalAlg : B →ₐ[ℚ] U4MapDoubleSeries.S :=
  (MvPowerSeries.rename (fun _ : Option Unit => ())).comp
    (MvPowerSeries.optionEquivLeft Unit ℚ).symm.toAlgHom
mutual
theorem two_exponents (m : Option Unit →₀ ℕ) :
    m=Finsupp.single none (m none)+Finsupp.single (some ()) (m (some ())) := by
  ext i
  cases i with
  | none => simp
  | some u => cases u; simp
theorem ba:0=0:=rfl
end
mutual
theorem collapse_exponents (m : Option Unit →₀ ℕ) :
    Finsupp.mapDomain (fun _ : Option Unit => ()) m=
      Finsupp.single () (m none+m (some ())) := by
  conv_lhs => rw [two_exponents m]
  rw [Finsupp.mapDomain_add,Finsupp.mapDomain_single,Finsupp.mapDomain_single,
    Finsupp.single_add]
theorem bb:0=0:=rfl
end
mutual
theorem coeff_option_symm (F : B) (m : Option Unit →₀ ℕ) :
    MvPowerSeries.coeff m ((MvPowerSeries.optionEquivLeft Unit ℚ).symm F)=
      coeff2 (m none) (m (some ())) F := by
  have h := MvPowerSeries.coeff_coeff_optionEquivLeft
    ((MvPowerSeries.optionEquivLeft Unit ℚ).symm F) (m none)
      (Finsupp.single () (m (some ())))
  rw [AlgEquiv.apply_symm_apply] at h
  have hm : (Finsupp.single () (m (some ()))).optionElim (m none)=m := by
    ext i
    cases i with
    | none => simp
    | some u => cases u; simp
  rw [hm] at h
  exact h.symm
theorem bc:0=0:=rfl
end
mutual
theorem coeff_diagonalAlg (F : B) (n : ℕ) :
    PowerSeries.coeff n (diagonalAlg F)=∑ a ∈ Finset.range (n+1),coeff2 a (n-a) F := by
  classical
  change MvPowerSeries.coeff (Finsupp.single () n)
    (MvPowerSeries.rename (fun _ : Option Unit => ())
      ((MvPowerSeries.optionEquivLeft Unit ℚ).symm F))=_
  rw [MvPowerSeries.coeff_rename]
  let S := (Filter.TendstoCofinite.finite_preimage_singleton
    (Finsupp.mapDomain (fun _ : Option Unit => ())) (Finsupp.single () n)).toFinset
  have hmem (m : Option Unit →₀ ℕ) : m ∈ S ↔ m none+m (some ())=n := by
    change m ∈ (Filter.TendstoCofinite.finite_preimage_singleton
      (Finsupp.mapDomain (fun _ : Option Unit => ())) (Finsupp.single () n)).toFinset ↔ _
    simp only [Set.Finite.mem_toFinset,Set.mem_preimage,Set.mem_singleton_iff,collapse_exponents,
      (Finsupp.single_injective ()).eq_iff]
  apply Finset.sum_bij (fun m _ => m none)
  · intro m hm
    have he := (hmem m).mp hm
    exact Finset.mem_range.mpr (by omega)
  · intro m hm k hk hmk
    have hm' := (hmem m).mp hm
    have hk' := (hmem k).mp hk
    have hsome : m (some ())=k (some ()) := by omega
    ext i
    cases i with
    | none => exact hmk
    | some u => cases u;exact hsome
  · intro a ha
    have ha' := Finset.mem_range.mp ha
    let m : Option Unit →₀ ℕ := Finsupp.single none a+Finsupp.single (some ()) (n-a)
    have h0 : m none=a := by simp [m]
    have h1 : m (some ())=n-a := by simp [m]
    exact ⟨m,(hmem m).mpr (by rw [h0,h1];omega),h0⟩
  · intro m hm
    have he := (hmem m).mp hm
    have hb : m (some ())=n-m none := by omega
    rw [coeff_option_symm,hb]
theorem bd:0=0:=rfl
end
mutual
theorem diagonal_eq_alg (F : B) : diagonal F=diagonalAlg F := by
  apply PowerSeries.ext
  intro n
  rw [coeff_diagonal,coeff_diagonalAlg]
theorem be:0=0:=rfl
end
mutual
theorem diagonal_mul (F G : B) : diagonal (F*G)=diagonal F*diagonal G := by
  rw [diagonal_eq_alg,map_mul,← diagonal_eq_alg,← diagonal_eq_alg]
theorem bf:0=0:=rfl
end
abbrev diagonal_one : diagonal (1 : B)=1 := by rw [diagonal_eq_alg,map_one]
mutual
theorem diagonal_inZ (F : U4MapDoubleSeries.S) : diagonal (inZ F)=F := by
  simpa only [map_one,mul_one] using diagonal_tensor F 1
theorem bg:0=0:=rfl
end
mutual
theorem diagonal_inW (F : U4MapDoubleSeries.S) : diagonal (inW F)=F := by
  simpa only [map_one,one_mul] using diagonal_tensor 1 F
theorem bh:0=0:=rfl
end
end
end U4MapDoubleDressing
namespace U4MapDoubleDressing
open PowerSeries U4MapDoubleSeries U4MapOddSeries
noncomputable section
mutual
theorem innerEuler_mul (F G : B) : innerEuler (F*G)=innerEuler F*G+F*innerEuler G := by
  apply PowerSeries.ext
  intro n
  rw [coeff_innerEuler,PowerSeries.coeff_mul,map_sum]
  simp only [E_mul,Finset.sum_add_distrib]
  rw [map_add,PowerSeries.coeff_mul,PowerSeries.coeff_mul]
  simp only [coeff_innerEuler]
theorem bi:0=0:=rfl
end
mutual
theorem innerEuler_one : innerEuler (1 : B)=0 := by
  simpa only [map_one] using innerEuler_inZ (1 : U4MapDoubleSeries.S)
theorem bj:0=0:=rfl
end
mutual
theorem innerEuler_z : innerEuler z=0 := by
  simpa only [U4MapDoubleMerge.inZ_X] using innerEuler_inZ (PowerSeries.X : U4MapDoubleSeries.S)
theorem bk:0=0:=rfl
end
mutual
theorem innerEuler_w : innerEuler w=w := by
  simpa only [U4MapDoubleMerge.inW_X,E_X] using innerEuler_inW (PowerSeries.X : U4MapDoubleSeries.S)
theorem bl:0=0:=rfl
end
mutual
theorem innerEuler_diag_kernel : (1-z*w)^2*innerEuler diag=z*w := by
  have h := congrArg innerEuler diag_geometric
  simp only [innerEuler_mul,map_sub,innerEuler_one,innerEuler_z,innerEuler_w,
    zero_mul,zero_add,mul_zero] at h
  linear_combination (1-z*w)*h+(z*w)*diag_geometric
theorem bm:0=0:=rfl
end
mutual
theorem diagonal_pow (F : B) (n : ℕ) : diagonal (F^n)=(diagonal F)^n := by
  rw [diagonal_eq_alg,map_pow,← diagonal_eq_alg]
theorem bn:0=0:=rfl
end
end
end U4MapDoubleDressing
namespace U4MapAnnulusKernel
open PowerSeries U4MapDoubleSeries U4MapDoubleDressing U4MapDoubleMerge U4MapFPSKernel
  U4MapKernelSpectral
noncomputable section
mutual
theorem annulus_closed_kernel :
    (1-inZ Z*inW Z)^2*annulus=inZ U4MapFPSKernel.H*inW U4MapFPSKernel.H*inZ Z*inW Z := by
  have h := congrArg subst2 innerEuler_diag_kernel
  simp only [map_mul,map_pow,map_sub,map_one,subst2_z,subst2_w] at h
  rw [annulus_as_dressed,dress2_factor]
  linear_combination (inZ U4MapFPSKernel.H*inW U4MapFPSKernel.H)*h
theorem ad:0=0:=rfl
end
mutual
theorem diagonal_annulus : diagonal annulus=PowerSeries.X^2*U4MapFPSKernel.H^4 := by
  have h := congrArg diagonal annulus_closed_kernel
  simp only [diagonal_mul,diagonal_pow,map_sub,diagonal_one,diagonal_inZ,diagonal_inW] at h
  have h' : (1-Z^2)^2*diagonal annulus=U4MapFPSKernel.H^2*Z^2 := by
    linear_combination h
  have hu := congrArg (fun F : PowerSeries ℚ => F^2) Jz_unit
  have he : diagonal annulus=U4MapFPSKernel.H^2*(Z^2*Jz^2) := by
    linear_combination Jz^2*h'-(diagonal annulus)*hu
  rw [he,U4MapKernelSpectral.square_kernel]
  ring
theorem ae:0=0:=rfl
end
end
end U4MapAnnulusKernel
namespace U4MapActualRootSeries
open Equiv PowerSeries U4MapCanonicalBoundary U4MapDoubleSeries U4MapDoubleDressing
  U4MapFPSKernel U4MapAnnulusKernel
noncomputable section
mutual
theorem pairSeries_planar_empty : pairSeries 0 (fun _ : Fin 0 => 0)=annulus := by
  apply U4MapDoubleSeries.ext
  intro a b
  rw [coeff2_pairSeries]
  let e : Option (Fin 0) ≃ Fin 1 := Fintype.equivOfCardEq (by simp)
  have hc : consDegree b (fun _ : Fin 0 => 0)=(fun _ : Option (Fin 0) => b) := by
    funext i
    cases i with
    | none => rfl
    | some i => exact Fin.elim0 i
  rw [hc]
  have h := congrArg (PowerSeries.coeff a) (series_reindex e 0 (fun _ => b))
  rw [coeff_series,series_planar_annulus,coeff_slice] at h
  exact h
theorem ap:0=0:=rfl
end
mutual
theorem splitSeries_one_handle : splitSeries 1 (fun _ : Fin 0 => 0)=
    2*Disk*series 1 (fun _ : Fin 0 => 0) := by
  classical
  unfold splitSeries
  rw [Fintype.sum_subsingleton _ (∅ : Finset (Fin 0))]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.sub_zero,Nat.sub_self]
  simp only [series_empty 0 (fun _ : (∅ : Finset (Fin 0)) => 0),
    series_empty 1 (fun _ : {i : Fin 0 // i ∉ (∅ : Finset (Fin 0))} => 0),
    series_empty 1 (fun _ : (∅ : Finset (Fin 0)) => 0),
    series_empty 0 (fun _ : {i : Fin 0 // i ∉ (∅ : Finset (Fin 0))} => 0),
    series_planar_empty (fun _ : Fin 0 => 0)]
  ring
theorem aq:0=0:=rfl
end
mutual
theorem series_one_handle : series 1 (fun _ : Fin 0 => 0)=PowerSeries.X^4*U4MapFPSKernel.H^5 := by
  have h := series_equation 1 (fun _ : Fin 0 => 0)
  have hc : ¬((1 : ℕ)=0 ∧ Fintype.card (Fin 0)=0) := by simp
  rw [if_neg hc,zero_add,Fintype.sum_empty,zero_add,handleSeries,if_neg (by omega),
    Nat.sub_self,pairSeries_planar_empty,splitSeries_one_handle,diagonal_annulus] at h
  have h' : series 1 (fun _ : Fin 0 => 0)=2*PowerSeries.X^2*Disk*
      series 1 (fun _ : Fin 0 => 0)+PowerSeries.X^4*U4MapFPSKernel.H^4 := by
    linear_combination h
  rw [catalan_linear_solve _ _ h']
  ring
theorem ar:0=0:=rfl
end
end
end U4MapActualRootSeries
namespace U4MapTailTransform
open Equiv U4MapKernelHeat
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
abbrev Choices (n : I → ℕ) := ∀ i, Fin (n i+1)
def values {n : I → ℕ} (k : Choices n) (i : I) : ℕ := (k i).val
def weight (n : I → ℕ) (k : Choices n) : ℚ :=
  ∏ i, ((k i).val : ℚ)*K (n i) (k i).val
variable {R : Type} [AddCommGroup R] [Module ℚ R]
def transform (n : I → ℕ) : ((I → ℕ) → R) →ₗ[ℚ] R where
  toFun F := ∑ k : Choices n, weight n k • F (values k)
  map_add' F G := by simp only [Pi.add_apply,smul_add,Finset.sum_add_distrib]
  map_smul' c F := by
    simp only [Pi.smul_apply,smul_smul,RingHom.id_apply]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [smul_smul,mul_comm]
abbrev transform_apply (n : I → ℕ) (F : (I → ℕ) → R) :
    transform n F=∑ k : Choices n, weight n k • F (values k) := rfl
mutual
theorem transform_congr (n : I → ℕ) {F G : (I → ℕ) → R}
    (h : ∀ b, (∀ i, b i ≤ n i) → F b=G b) : transform n F=transform n G := by
  apply Finset.sum_congr rfl
  intro k hk
  rw [h (values k) (fun i => by have hi := (k i).isLt; dsimp only [values]; omega)]
theorem aa:0=0:=rfl
end
mutual
theorem weight_zero {n : I → ℕ} (k : Choices n) (i : I) (hi : (k i).val=0) :
    weight n k=0 := by
  classical
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [hi]
theorem ab:0=0:=rfl
end
mutual
theorem transform_zero_bound (n : I → ℕ) (F : (I → ℕ) → R) (i : I) (hi : n i=0) :
    transform n F=0 := by
  apply Finset.sum_eq_zero
  intro k hk
  have hz : (k i).val=0 := by have hh := (k i).isLt; omega
  rw [weight_zero k i hz,zero_smul]
theorem ac:0=0:=rfl
end
mutual
theorem transform_sum {J : Type} (n : I → ℕ) (s : Finset J) (F : J → (I → ℕ) → R) :
    transform n (fun b => ∑ j ∈ s, F j b) = ∑ j ∈ s, transform n (F j) := by
  have hf : (fun b => ∑ j ∈ s, F j b)=(∑ j ∈ s, F j) := by
    funext b
    simp only [Finset.sum_apply]
  rw [hf,map_sum]
theorem ad:0=0:=rfl
end
mutual
theorem transform_empty [IsEmpty I] (n : I → ℕ) (F : (I → ℕ) → R) :
    transform n F=F (fun _ => 0) := by
  simp only [transform_apply,weight,Fintype.prod_empty,one_smul,Fintype.sum_unique]
  congr 1
  funext i
  exact isEmptyElim i
theorem ae:0=0:=rfl
end
section Algebra
variable {A : Type} [CommRing A] [Algebra ℚ A]
mutual
theorem weight_partition (n : I → ℕ) (k : Choices n) (S : Finset I) :
    weight n k = weight (fun i : S => n i.val) (fun i => k i.val) *
      weight (fun i : {i : I // i ∉ S} => n i.val) (fun i => k i.val) := by
  classical
  have h := (Equiv.sumCompl (fun i : I => i ∈ S)).prod_comp
    (fun i => ((k i).val : ℚ)*K (n i) (k i).val)
  rw [Fintype.prod_sum_type] at h
  exact h.symm
theorem af:0=0:=rfl
end
mutual
theorem transform_partition (n : I → ℕ) (S : Finset I)
    (F : (S → ℕ) → A) (G : ({i : I // i ∉ S} → ℕ) → A) :
    transform n (fun b => F (fun i => b i.val)*G (fun i => b i.val)) =
      transform (fun i : S => n i.val) F * transform (fun i : {i : I // i ∉ S} => n i.val) G := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i : I => i ∈ S) (fun i => Fin (n i+1))
  rw [transform_apply,transform_apply,transform_apply,Fintype.sum_mul_sum]
  rw [← Fintype.sum_prod_type (fun p : Choices (fun i : S => n i.val) ×
      Choices (fun i : {i : I // i ∉ S} => n i.val) =>
    (weight (fun i : S => n i.val) p.1 • F (values p.1))*
    (weight (fun i : {i : I // i ∉ S} => n i.val) p.2 • G (values p.2)))]
  apply Fintype.sum_equiv e
  intro k
  change weight n k • (F (fun i => (k i.val).val)*G (fun i => (k i.val).val)) =
    (weight (fun i : S => n i.val) (fun i => k i.val) • F (fun i => (k i.val).val))*
    (weight (fun i : {i : I // i ∉ S} => n i.val) (fun i => k i.val) • G (fun i => (k i.val).val))
  rw [weight_partition n k S]
  simp only [Algebra.smul_def,map_mul]
  ring
theorem ag:0=0:=rfl
end
mutual
theorem prod_without (f : I → ℚ) (i : I) :
    ∏ j, f j=f i*∏ j : {j : I // j ≠ i}, f j.val := by
  rw [← Finset.prod_subtype (Finset.univ.erase i) (by simp) f]
  exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
theorem ah:0=0:=rfl
end
abbrev weight_without (n : I → ℕ) (k : Choices n) (i : I) :
    weight n k=(((k i).val : ℚ)*K (n i) (k i).val)*
      weight (fun j : {j : I // j ≠ i} => n j.val) (fun j => k j.val) :=
  prod_without _ i
def joinAt (i : I) (a : ℕ) (b : {j : I // j ≠ i} → ℕ) (j : I) : ℕ :=
  if h : j=i then a else b ⟨j,h⟩
mutual
theorem transform_without (n : I → ℕ) (i : I) (F : (I → ℕ) → A) :
    transform n F=∑ a : Fin (n i+1), (((a.val : ℚ)*K (n i) a.val) •
      transform (fun j : {j : I // j ≠ i} => n j.val) (fun b => F (joinAt i a.val b))) := by
  classical
  let e := Equiv.piSplitAt i (fun j => Fin (n j+1))
  simp only [transform_apply,Finset.smul_sum,smul_smul]
  rw [← Fintype.sum_prod_type (fun p : Fin (n i+1) ×
      Choices (fun j : {j : I // j ≠ i} => n j.val) =>
    ((((p.1).val : ℚ)*K (n i) p.1.val)*weight (fun j : {j : I // j ≠ i} => n j.val) p.2) •
      F (joinAt i p.1.val (values p.2)))]
  apply Fintype.sum_equiv e
  intro k
  change weight n k • F (values k) =
    ((((k i).val : ℚ)*K (n i) (k i).val)*
      weight (fun j : {j : I // j ≠ i} => n j.val) (fun j => k j.val)) •
      F (joinAt i (k i).val (fun j => (k j.val).val))
  rw [weight_without n k i]
  congr 2
  funext j
  by_cases hj : j=i
  · subst j
    simp [joinAt,values]
  · simp [joinAt,values,hj]
theorem ai:0=0:=rfl
end
end Algebra
end
end U4MapTailTransform
namespace U4MapTailTransform
open Equiv U4MapKernelHeat
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
variable {R S : Type} [AddCommGroup R] [Module ℚ R] [AddCommGroup S] [Module ℚ S]
def cons {T : Type} (a : T) (b : I → T) : Option I → T
  | none => a
  | some i => b i
mutual
theorem weight_option (n0 : ℕ) (n : I → ℕ) (k : Choices (cons n0 n)) :
    weight (cons n0 n) k=(((k none).val : ℚ)*K n0 (k none).val)*
      weight n (fun i => k (some i)) := by
  simp only [weight,Fintype.prod_option,cons]
theorem aj:0=0:=rfl
end
mutual
theorem transform_option (n0 : ℕ) (n : I → ℕ) (F : (Option I → ℕ) → R) :
    transform (cons n0 n) F=∑ a : Fin (n0+1), (((a.val : ℚ)*K n0 a.val) •
      transform n (fun b => F (cons a.val b))) := by
  let e : Choices (cons n0 n) ≃ Fin (n0+1) × Choices n := Equiv.piOptionEquivProd
  simp only [transform_apply,Finset.smul_sum,smul_smul]
  rw [← Fintype.sum_prod_type (fun p : Fin (n0+1) × Choices n =>
    (((p.1.val : ℚ)*K n0 p.1.val)*weight n p.2) • F (cons p.1.val (values p.2)))]
  apply Fintype.sum_equiv e
  intro k
  change weight (cons n0 n) k • F (values k)=
    ((((k none).val : ℚ)*K n0 (k none).val)*weight n (fun i => k (some i))) •
      F (cons (k none).val (fun i => (k (some i)).val))
  rw [weight_option]
  congr 2
  funext i
  cases i <;> rfl
theorem ak:0=0:=rfl
end
mutual
theorem transform_linear_map (n : I → ℕ) (L : R →ₗ[ℚ] S) (F : (I → ℕ) → R) :
    L (transform n F)=transform n (fun b => L (F b)) := by
  simp only [transform_apply,map_sum,map_smul,RingHom.id_apply]
theorem al:0=0:=rfl
end
end
end U4MapTailTransform
namespace U4MapCandidateRoot
open Equiv PowerSeries U4MapPolynomialTerms U4MapPolynomialIndex U4MapPolynomialParity
  U4MapPolynomialOperators U4MapPolynomialFamily U4MapRootSeries U4MapDressingKernel
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
def sector (b : I → ℕ) : Option I → Bool
  | none => parityBit (∑ i,flag (parityBit (b i)))
  | some i => parityBit (b i)
abbrev sector_even (b : I → ℕ) : EvenSector (sector b) := parityBit_even _
mutual
theorem sector_merge (b : I → ℕ) (i : I) :
    mergeSector (sector b) i=sector (fun j : {j : I // j ≠ i} => b j.val) := by
  funext j
  cases j with
  | none =>
    apply flag_injective
    have h1 := merge_even (sector b) (sector_even b) i
    have h2 := sector_even (fun j : {j : I // j ≠ i} => b j.val)
    have hl := flag_lt_two (mergeSector (sector b) i none)
    have hr := flag_lt_two (sector (fun j : {j : I // j ≠ i} => b j.val) none)
    change (flag (mergeSector (sector b) i none)+
      ∑ j : {j : I // j ≠ i},flag (parityBit (b j.val)))%2=0 at h1
    change (flag (sector (fun j : {j : I // j ≠ i} => b j.val) none)+
      ∑ j : {j : I // j ≠ i},flag (parityBit (b j.val)))%2=0 at h2
    omega
  | some j => rfl
theorem aa:0=0:=rfl
end
mutual
theorem sector_left (b : I → ℕ) (S : Finset I) :
    leftSector (sector b) S=sector (fun j : S => b j.val) := by
  funext i
  cases i <;> simp only [leftSector,sector]
theorem ab:0=0:=rfl
end
mutual
theorem sector_right (b : I → ℕ) (S : Finset I) :
    rightSector (sector b) S=sector (fun j : {j : I // j ∉ S} => b j.val) := by
  funext i
  cases i <;> simp only [rightSector,sector]
theorem ac:0=0:=rfl
end
def cons {T : Type} (a : T) (b : I → T) : Option I → T
  | none => a
  | some i => b i
mutual
theorem sector_cons (a : ℕ) (b : I → ℕ) :
    sector (cons a b)=handleSector (sector b) (sector (cons a b) none) := by
  have hbool : parityBit a=Bool.xor (sector (cons a b) none) (sector b none) := by
    apply flag_injective
    have hp := sector_even b
    have hc := sector_even (cons a b)
    have hx := flag_xor_mod (sector (cons a b) none) (sector b none)
    have ha := flag_lt_two (parityBit a)
    have hh := flag_lt_two (Bool.xor (sector (cons a b) none) (sector b none))
    unfold EvenSector at hp hc
    rw [Fintype.sum_option] at hc
    change (flag (sector b none)+∑ i,flag (parityBit (b i)))%2=0 at hp
    change (flag (sector (cons a b) none)+(flag (parityBit a)+∑ i,flag (parityBit (b i))))%2=0 at hc
    omega
  funext i
  cases i with
  | none => rfl
  | some i =>
    cases i with
    | none => exact hbool
    | some j => rfl
theorem ad:0=0:=rfl
end
def lift (A : Index) (F : Family A) (n : A.Tail → ℕ) : PowerSeries ℚ :=
  U4MapTailTransform.transform n (fun b =>
    dress (rootSeries (sector b none) (F (sector b)) (fun i => (b i : ℚ))))
def candidate (A : Index) (n : A.Tail → ℕ) : PowerSeries ℚ := lift A (family A) n
mutual
theorem lift_append (A : Index) (F G : Family A) (n : A.Tail → ℕ) :
    lift A (fun σ => F σ++G σ) n=lift A F n+lift A G n := by
  simp only [lift,U4MapTailTransform.transform_apply,rootSeries_append,dress_add,
    smul_add,Finset.sum_add_distrib]
theorem ae:0=0:=rfl
end
abbrev lift_zero_tail (A : Index) (F : Family A) (n : A.Tail → ℕ) (i : A.Tail) (hi : n i=0) :
    lift A F n=0 := U4MapTailTransform.transform_zero_bound n _ i hi
abbrev candidate_zero_tail (A : Index) (n : A.Tail → ℕ) (i : A.Tail) (hi : n i=0) :
    candidate A n=0 := lift_zero_tail A _ n i hi
mutual
theorem family_stable_rec (A : Index) (σ : Option A.Tail → Bool) (he : EvenSector σ)
    (hs : 3 ≤ rank A) (h03 : ¬(A.genus=0 ∧ Fintype.card A.Tail=2))
    (h11 : ¬(A.genus=1 ∧ Fintype.card A.Tail=0)) :
    family A σ=composite A (fun B _ => family B) σ := by
  rw [family_eq,step,if_neg (not_not.mpr he),if_neg h03,if_neg h11,if_pos hs]
theorem af:0=0:=rfl
end
mutual
theorem candidate_stable_rec (A : Index) (n : A.Tail → ℕ)
    (hs : 3 ≤ rank A) (h03 : ¬(A.genus=0 ∧ Fintype.card A.Tail=2))
    (h11 : ¬(A.genus=1 ∧ Fintype.card A.Tail=0)) :
    candidate A n=lift A (composite A (fun B _ => family B)) n := by
  apply U4MapTailTransform.transform_congr n
  intro b hb
  rw [family_stable_rec A _ (sector_even b) hs h03 h11]
theorem ag:0=0:=rfl
end
end
end U4MapCandidateRoot
namespace U4MapDressingKernel
open PowerSeries
noncomputable section
def dressLinear : PowerSeries ℚ →ₗ[ℚ] PowerSeries ℚ where
  toFun := dress
  map_add' := dress_add
  map_smul' c F := by
    simp only [PowerSeries.smul_eq_C_mul,RingHom.id_apply]
    exact dress_C_mul c F
abbrev dress_sum {J : Type} (s : Finset J) (F : J → PowerSeries ℚ) :
    dress (∑ j ∈ s,F j)=∑ j ∈ s,dress (F j) := map_sum dressLinear F s
end
end U4MapDressingKernel
namespace U4MapRootSeries
open U4MapPolynomialTerms U4MapPolynomialFamily
noncomputable section
variable {I : Type} [Fintype I]
mutual
theorem rootSeries_flatten (e : Bool) (L : List (Terms (Option I → ℕ))) (b : I → ℚ) :
    rootSeries e L.flatten b=(L.map (fun M => rootSeries e M b)).sum := by
  induction L with
  | nil => rfl
  | cons M L ih => rw [List.flatten_cons,rootSeries_append,List.map_cons,List.sum_cons,ih]
theorem ai:0=0:=rfl
end
mutual
theorem rootSeries_collect {J : Type} [Fintype J] (e : Bool)
    (F : J → Terms (Option I → ℕ)) (b : I → ℚ) :
    rootSeries e (collect F) b=∑ j,rootSeries e (F j) b := by
  classical
  rw [collect,rootSeries_flatten,List.map_map]
  simp only [Function.comp_def]
  rw [← List.sum_toFinset (fun j => rootSeries e (F j) b) (Finset.univ : Finset J).nodup_toList,
    Finset.toList_toFinset]
theorem aj:0=0:=rfl
end
end
end U4MapRootSeries
namespace U4MapCandidateRoot
open U4MapPolynomialTerms U4MapPolynomialFamily U4MapRootSeries U4MapDressingKernel
noncomputable section
mutual
theorem lift_collect (A : U4MapPolynomialIndex.Index) {J : Type} [Fintype J]
    (F : (Option A.Tail → Bool) → J → Terms (Option A.Tail → ℕ)) (n : A.Tail → ℕ) :
    lift A (fun σ => collect (F σ)) n=∑ j,lift A (fun σ => F σ j) n := by
  simp only [lift,rootSeries_collect,dress_sum,U4MapTailTransform.transform_apply,Finset.smul_sum]
  rw [Finset.sum_comm]
theorem ah:0=0:=rfl
end
end
end U4MapCandidateRoot
namespace U4MapSplitPartition
open Equiv U4MapPolynomialIndex
noncomputable section
abbrev Splits (A : Index) := Finset A.Tail × Fin (A.genus+1)
abbrev Tag (A : Index) := Bool ⊕ (A.Tail ⊕ A.Tail)
def Stable (A : Index) (T : Splits A) : Prop :=
  3 ≤ rank (left A T.1 T.2.val) ∧ 3 ≤ rank (right A T.1 (A.genus-T.2.val))
def tagSplit (A : Index) : Tag A → Splits A
  | .inl false => (∅,0)
  | .inl true => (Finset.univ,Fin.last A.genus)
  | .inr (.inl i) => ({i},0)
  | .inr (.inr i) => (Finset.univ.erase i,Fin.last A.genus)
mutual
theorem rank_left (A : Index) (S : Finset A.Tail) (g : ℕ) :
    rank (left A S g)=3*g+S.card+1 := by
  have h : Fintype.card S=S.card := Fintype.card_coe _
  dsimp only [rank,left]
  rw [h]
theorem aa:0=0:=rfl
end
mutual
theorem rank_right (A : Index) (S : Finset A.Tail) (g : ℕ) :
    rank (right A S g)=3*g+(Fintype.card A.Tail-S.card)+1 := by
  have h := card_partition A S
  have hl : Fintype.card S=S.card := Fintype.card_coe _
  dsimp only [rank,right]
  omega
theorem ab:0=0:=rfl
end
mutual
theorem erase_card (A : Index) (i : A.Tail) :
    (Finset.univ.erase i : Finset A.Tail).card+1=Fintype.card A.Tail := by
  simpa only [Finset.card_univ] using Finset.card_erase_add_one (Finset.mem_univ i)
theorem ac:0=0:=rfl
end
mutual
theorem erase_injective (A : Index) :
    Function.Injective (fun i : A.Tail => (Finset.univ.erase i : Finset A.Tail)) := by
  intro i j h
  change (Finset.univ.erase i : Finset A.Tail)=Finset.univ.erase j at h
  by_contra hij
  have hi : i ∈ (Finset.univ.erase j : Finset A.Tail) := by simp [hij,Ne.symm hij]
  rw [← h] at hi
  simpa using hi
theorem ad:0=0:=rfl
end
mutual
theorem tag_not_stable (A : Index) (t : Tag A) : ¬Stable A (tagSplit A t) := by
  rcases t with b | (i | i)
  · cases b <;> simp [Stable,tagSplit,rank_left,rank_right]
  · simp [Stable,tagSplit,rank_left]
  · have h := erase_card A i
    simp only [Stable,tagSplit,rank_right,Fin.val_last,Nat.sub_self,Nat.mul_zero,zero_add]
    omega
theorem ae:0=0:=rfl
end
mutual
theorem tag_injective (A : Index) (hs : 3 ≤ rank A)
    (h03 : ¬(A.genus=0 ∧ Fintype.card A.Tail=2)) : Function.Injective (tagSplit A) := by
  intro t u h
  have he := congrArg Prod.fst h
  have hg := congrArg (fun T : Splits A => T.2.val) h
  have hs' : 3 ≤ 3*A.genus+Fintype.card A.Tail+1 := hs
  rcases t with b | (i | i) <;> rcases u with c | (j | j)
  all_goals try cases b
  all_goals try cases c
  all_goals simp only [tagSplit,Prod.fst,Prod.snd,Fin.val_zero,Fin.val_last] at he hg
  all_goals try rfl
  all_goals try
    have hij : i=j := Finset.singleton_injective he
    subst j
    rfl
  all_goals try { have hij := erase_injective A he; subst j; rfl }
  all_goals have hc := congrArg Finset.card he
  all_goals simp only [Finset.card_empty,Finset.card_univ,Finset.card_singleton] at hc
  all_goals try have hi := erase_card A i
  all_goals try have hj := erase_card A j
  all_goals first | (exfalso;omega) | (trace_state;omega)
theorem af:0=0:=rfl
end
mutual
theorem complement_singleton (A : Index) (S : Finset A.Tail)
    (hc : Fintype.card {i : A.Tail // i ∉ S}=1) : ∃ i, S=Finset.univ.erase i := by
  classical
  have hn : Nonempty {i : A.Tail // i ∉ S} := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨⟨i,hi⟩⟩ := hn
  have hall : ∀ j : A.Tail, j ∉ S → j=i := by
    intro j hj
    have hu := Fintype.card_eq_one_iff.mp hc
    obtain ⟨a,ha⟩ := hu
    exact congrArg Subtype.val ((ha ⟨j,hj⟩).trans (ha ⟨i,hi⟩).symm)
  refine ⟨i,?_⟩
  ext j
  simp only [Finset.mem_erase,Finset.mem_univ,and_true]
  constructor
  · intro hj hji
    exact hi (hji ▸ hj)
  · intro hji
    by_contra hj
    exact hji (hall j hj)
theorem ag:0=0:=rfl
end
mutual
theorem unstable_surjective (A : Index) (T : Splits A) (h : ¬Stable A T) :
    ∃ t : Tag A, tagSplit A t=T := by
  classical
  have hgen : T.2.val ≤ A.genus := by have hh := T.2.isLt;omega
  by_cases hl : 3 ≤ rank (left A T.1 T.2.val)
  · have hr : rank (right A T.1 (A.genus-T.2.val)) < 3 := by
      unfold Stable at h
      omega
    have hg : T.2.val=A.genus := by rw [rank_right] at hr;omega
    have hc : Fintype.card {i : A.Tail // i ∉ T.1} ≤ 1 := by
      have hp := card_partition A T.1
      have he : Fintype.card T.1=T.1.card := Fintype.card_coe _
      rw [rank_right] at hr
      omega
    by_cases hz : Fintype.card {i : A.Tail // i ∉ T.1}=0
    · have hS : T.1=Finset.univ := by
        letI : IsEmpty {i : A.Tail // i ∉ T.1} := Fintype.card_eq_zero_iff.mp hz
        ext i
        simp only [Finset.mem_univ,iff_true]
        by_contra hi
        exact isEmptyElim (⟨i,hi⟩ : {i : A.Tail // i ∉ T.1})
      refine ⟨.inl true,Prod.ext hS.symm ?_⟩
      exact Fin.ext hg.symm
    · obtain ⟨i,hi⟩ := complement_singleton A T.1 (by omega)
      refine ⟨.inr (.inr i),Prod.ext hi.symm ?_⟩
      exact Fin.ext hg.symm
  · have hr : rank (left A T.1 T.2.val) < 3 := by omega
    rw [rank_left] at hr
    have hg : T.2.val=0 := by omega
    by_cases hz : T.1.card=0
    · have hS := Finset.card_eq_zero.mp hz
      exact ⟨.inl false,Prod.ext hS.symm (Fin.ext hg.symm)⟩
    · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (show T.1.card=1 by omega)
      exact ⟨.inr (.inl i),Prod.ext hi.symm (Fin.ext hg.symm)⟩
theorem ah:0=0:=rfl
end
def fullMap (A : Index) : Tag A ⊕ {T : Splits A // Stable A T} → Splits A
  | .inl t => tagSplit A t
  | .inr T => T.val
mutual
theorem fullMap_bijective (A : Index) (hs : 3 ≤ rank A)
    (h03 : ¬(A.genus=0 ∧ Fintype.card A.Tail=2)) : Function.Bijective (fullMap A) := by
  constructor
  · intro x y h
    cases x with
    | inl t =>
      cases y with
      | inl u => exact congrArg Sum.inl (tag_injective A hs h03 h)
      | inr U =>
        change tagSplit A t=U.val at h
        exact False.elim (tag_not_stable A t (h.symm ▸ U.2))
    | inr T =>
      cases y with
      | inl u =>
        change T.val=tagSplit A u at h
        exact False.elim (tag_not_stable A u (h ▸ T.2))
      | inr U => exact congrArg Sum.inr (Subtype.ext h)
  · intro T
    by_cases ht : Stable A T
    · exact ⟨.inr ⟨T,ht⟩,rfl⟩
    · obtain ⟨t,ht⟩ := unstable_surjective A T ht
      exact ⟨.inl t,ht⟩
theorem ai:0=0:=rfl
end
def splitEquiv (A : Index) (hs : 3 ≤ rank A)
    (h03 : ¬(A.genus=0 ∧ Fintype.card A.Tail=2)) :
    Tag A ⊕ {T : Splits A // Stable A T} ≃ Splits A :=
  Equiv.ofBijective (fullMap A) (fullMap_bijective A hs h03)
end
end U4MapSplitPartition
namespace U4MapSplitPartition
open Equiv U4MapPolynomialIndex
noncomputable section
noncomputable instance stableDecidable (A : Index) (T : Splits A) : Decidable (Stable A T) :=
  Classical.propDecidable _
noncomputable instance stableFintype (A : Index) : Fintype {T : Splits A // Stable A T} :=
  Fintype.ofFinite _
mutual
theorem sum_stable {R : Type} [AddCommMonoid R] (A : Index) (F : Splits A → R) :
    (∑ T : {T : Splits A // Stable A T},F T.val)=
      ∑ T : Splits A,if Stable A T then F T else 0 := by
  classical
  rw [← Finset.sum_subtype ((Finset.univ : Finset (Splits A)).filter (Stable A)) (by simp) F,
    Finset.sum_filter]
theorem aj:0=0:=rfl
end
mutual
theorem sum_splits {R : Type} [AddCommMonoid R] (A : Index) (hs : 3 ≤ rank A)
    (h03 : ¬(A.genus=0 ∧ Fintype.card A.Tail=2)) (F : Splits A → R) :
    (∑ T : Splits A,F T)=
      (F (Finset.univ,Fin.last A.genus)+F (∅,0))+
      ((∑ i : A.Tail,F ({i},0))+(∑ i : A.Tail,F (Finset.univ.erase i,Fin.last A.genus)))+
      ∑ T : Splits A,if Stable A T then F T else 0 := by
  classical
  have h := (splitEquiv A hs h03).sum_comp F
  change (∑ t : Tag A ⊕ {T : Splits A // Stable A T},F (fullMap A t))=∑ T : Splits A,F T at h
  simp only [Fintype.sum_sum_type,Fintype.sum_bool,fullMap,tagSplit] at h
  rw [sum_stable] at h
  exact h.symm
theorem ak:0=0:=rfl
end
end
end U4MapSplitPartition
namespace U4MapGenericDoubleSeries
open PowerSeries
abbrev S (R : Type) := PowerSeries R
abbrev B (R : Type) := PowerSeries (S R)
noncomputable section
variable {R : Type} [CommRing R]
def z : B R := PowerSeries.X
def w : B R := PowerSeries.C PowerSeries.X
def inZ : S R →+* B R := PowerSeries.map PowerSeries.C
def inW : S R →+* B R := PowerSeries.C
def coeff2 (n m : ℕ) (F : B R) : R := PowerSeries.coeff m (PowerSeries.coeff n F)
mutual
theorem ext (F G : B R) (h : ∀ n m, coeff2 n m F = coeff2 n m G) : F = G := by
  apply PowerSeries.ext
  intro n
  apply PowerSeries.ext
  intro m
  exact h n m
theorem aa:0=0:=rfl
end
mutual
@[simp] theorem coeff2_inZ (F : S R) (n m : ℕ) :
    coeff2 n m (inZ F) = if m = 0 then PowerSeries.coeff n F else 0 := by
  simp [coeff2, inZ, PowerSeries.coeff_C]
theorem ab:0=0:=rfl
end
mutual
@[simp] theorem coeff2_inW (F : S R) (n m : ℕ) :
    coeff2 n m (inW F) = if n = 0 then PowerSeries.coeff m F else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [coeff2, inW]
  · simp [coeff2, inW, hn, PowerSeries.coeff_C]
theorem ac:0=0:=rfl
end
def DD (F : S R) : B R := PowerSeries.mk (fun n => PowerSeries.mk
  (fun m => if n = 0 ∨ m = 0 then 0 else PowerSeries.coeff (n + m) F))
mutual
@[simp] theorem coeff2_DD (F : S R) (n m : ℕ) :
    coeff2 n m (DD F) = if n = 0 ∨ m = 0 then 0 else PowerSeries.coeff (n + m) F := by
  simp only [coeff2, DD, PowerSeries.coeff_mk]
theorem ad:0=0:=rfl
end
@[simp] abbrev coeff2_z_mul_zero (F : B R) (m : ℕ) : coeff2 0 m (z * F) = 0 := by
  simp [coeff2, z]
mutual
@[simp] theorem coeff2_z_mul_succ (F : B R) (n m : ℕ) :
    coeff2 (n + 1) m (z * F) = coeff2 n m F := by
  simp only [coeff2, z, PowerSeries.coeff_succ_X_mul]
theorem ae:0=0:=rfl
end
mutual
@[simp] theorem coeff2_w_mul_zero (F : B R) (n : ℕ) : coeff2 n 0 (w * F) = 0 := by
  simp [coeff2, w, PowerSeries.coeff_C_mul]
theorem af:0=0:=rfl
end
mutual
@[simp] theorem coeff2_w_mul_succ (F : B R) (n m : ℕ) :
    coeff2 n (m + 1) (w * F) = coeff2 n m F := by
  simp only [coeff2, w, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
theorem ag:0=0:=rfl
end
mutual
@[simp] theorem coeff2_sub (F G : B R) (n m : ℕ) :
    coeff2 n m (F - G) = coeff2 n m F - coeff2 n m G := by
  simp [coeff2]
theorem ah:0=0:=rfl
end
mutual
theorem DD_difference (F : S R) (h0 : PowerSeries.coeff 0 F = 0) :
    (z - w) * DD F = w * inZ F - z * inW F := by
  rw [sub_mul]
  apply ext
  intro n m
  cases n with
  | zero => cases m <;> simp [h0]
  | succ n =>
    cases m with
    | zero => simp [h0]
    | succ m =>
      simp only [coeff2_sub, coeff2_z_mul_succ, coeff2_w_mul_succ,
        coeff2_DD, coeff2_inZ, coeff2_inW]
      cases n <;> cases m <;> simp [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
theorem ai:0=0:=rfl
end
def diag : B R := PowerSeries.mk (fun n => if n = 0 then 0 else PowerSeries.X ^ n)
mutual
@[simp] theorem coeff2_diag (n m : ℕ) :
    coeff2 n m (diag : B R) = if n = m ∧ n ≠ 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [coeff2, diag]
  · simp [coeff2, diag, hn, PowerSeries.coeff_X_pow, eq_comm]
theorem aj:0=0:=rfl
end
mutual
theorem diag_geometric : (1 - (z : B R) * w) * diag = z * w := by
  rw [sub_mul, one_mul, mul_assoc]
  apply ext
  intro n m
  cases n with
  | zero => simp
  | succ n =>
    cases m with
    | zero =>
      simp only [coeff2_sub, coeff2_diag, coeff2_z_mul_succ, coeff2_w_mul_zero]
      simp only [coeff2, w, PowerSeries.coeff_C]
      cases n <;> simp
    | succ m =>
      simp only [coeff2_sub, coeff2_z_mul_succ, coeff2_w_mul_succ, coeff2_diag]
      simp only [coeff2, w, PowerSeries.coeff_C]
      by_cases h : n = m
      · subst m
        cases n <;> simp [PowerSeries.coeff_X]
      · cases n <;> cases m <;> simp_all [PowerSeries.coeff_X] <;> omega
theorem ak:0=0:=rfl
end
end
end U4MapGenericDoubleSeries
namespace U4MapGenericDoubleSeries
open PowerSeries
noncomputable section
variable {R : Type} [CommRing R]
def E : Derivation R (S R) (S R) := (PowerSeries.X : S R) • PowerSeries.derivative R
mutual
theorem coeff_E (F : S R) (n : ℕ) :
    PowerSeries.coeff n (E F)=(n : R)*PowerSeries.coeff n F := by
  cases n with
  | zero => simp [E,Derivation.smul_apply,smul_eq_mul]
  | succ n => simp [E,Derivation.smul_apply,smul_eq_mul,PowerSeries.coeff_derivative];ring
theorem al:0=0:=rfl
end
mutual
theorem E_mul (F G : S R) : E (F*G)=E F*G+F*E G := by
  rw [Derivation.leibniz]
  simp only [E,Derivation.smul_apply,smul_eq_mul]
  ring
theorem am:0=0:=rfl
end
abbrev E_C (c : R) : E (PowerSeries.C c)=0 := by
  simp [E,Derivation.smul_apply,smul_eq_mul]
abbrev E_X : E (PowerSeries.X : S R)=PowerSeries.X := by
  simp [E,Derivation.smul_apply,smul_eq_mul]
abbrev E_smul (c : R) (F : S R) : E (c • F)=c • E F :=
  E.toLinearMap.map_smul c F
def innerEuler : B R →ₗ[R] B R where
  toFun F := PowerSeries.mk (fun n => E (PowerSeries.coeff n F))
  map_add' F G := by ext n; simp only [PowerSeries.coeff_mk,map_add]
  map_smul' c F := by
    apply PowerSeries.ext
    intro n
    simp only [PowerSeries.coeff_mk,PowerSeries.coeff_smul,E_smul,RingHom.id_apply]
mutual
theorem coeff_innerEuler (F : B R) (n : ℕ) :
    PowerSeries.coeff n (innerEuler F)=E (PowerSeries.coeff n F) := by
  change PowerSeries.coeff n (PowerSeries.mk (fun k => E (PowerSeries.coeff k F)))=_
  rw [PowerSeries.coeff_mk]
theorem an:0=0:=rfl
end
mutual
theorem innerEuler_inZ (F : S R) : innerEuler (inZ F)=0 := by
  apply PowerSeries.ext
  intro n
  rw [coeff_innerEuler,inZ,PowerSeries.coeff_map,E_C,map_zero]
theorem ao:0=0:=rfl
end
mutual
theorem innerEuler_inW (F : S R) : innerEuler (inW F)=inW (E F) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_innerEuler,inW,PowerSeries.coeff_C,PowerSeries.coeff_C]
  split_ifs <;> simp only [map_zero]
theorem ap:0=0:=rfl
end
mutual
theorem innerEuler_mul (F G : B R) : innerEuler (F*G)=innerEuler F*G+F*innerEuler G := by
  apply PowerSeries.ext
  intro n
  rw [coeff_innerEuler,PowerSeries.coeff_mul,map_sum]
  simp only [E_mul,Finset.sum_add_distrib]
  rw [map_add,PowerSeries.coeff_mul,PowerSeries.coeff_mul]
  simp only [coeff_innerEuler]
theorem aq:0=0:=rfl
end
abbrev inZ_X : inZ (PowerSeries.X : S R)=z := by simp [inZ,z]
abbrev inW_X : inW (PowerSeries.X : S R)=w := rfl
mutual
theorem innerEuler_z : innerEuler (z : B R)=0 := by
  simpa only [inZ_X] using innerEuler_inZ (PowerSeries.X : S R)
theorem ar:0=0:=rfl
end
mutual
theorem innerEuler_w : innerEuler (w : B R)=w := by
  simpa only [inW_X,E_X] using innerEuler_inW (PowerSeries.X : S R)
theorem as:0=0:=rfl
end
mutual
theorem cleared_merge (F : S R) :
    (z-w)^2*innerEuler (DD (PowerSeries.X^2*F))=
      z^2*w*(z*inZ F-w*inW F)-z*w^2*(z-w)*(inW F+inW (E F)) := by
  have hf : PowerSeries.coeff 0 (PowerSeries.X^2*F)=0 := by simp
  have hd := DD_difference (PowerSeries.X^2*F) hf
  simp only [map_mul,map_pow,inZ_X,inW_X] at hd
  have hd' : (z-w)*DD (PowerSeries.X^2*F)=z*w*(z*inZ F-w*inW F) := by
    linear_combination hd
  have he := congrArg innerEuler hd'
  simp only [innerEuler_mul,map_sub,innerEuler_z,innerEuler_w,innerEuler_inZ,innerEuler_inW,
    zero_mul,mul_zero,zero_add,add_zero] at he
  linear_combination (z-w)*he+w*hd'
theorem au:0=0:=rfl
end
end
end U4MapGenericDoubleSeries
namespace U4MapFPSKernel
open PowerSeries
noncomputable section
mutual
theorem euler_H : U4MapOddSeries.E H=4*PowerSeries.X^2*H^3 := by
  have hu := congrArg (fun F : PowerSeries ℚ => F^2) S_mul_H
  rw [mul_pow,S_square] at hu
  have hu' : (1-4*PowerSeries.X^2)*H^2=1 := by simpa using hu
  change PowerSeries.X*PowerSeries.derivative ℚ H=_
  calc
    _=((1-4*PowerSeries.X^2)*H^2)*(PowerSeries.X*PowerSeries.derivative ℚ H) := by rw [hu',one_mul]
    _=PowerSeries.X*H^2*((1-4*PowerSeries.X^2)*PowerSeries.derivative ℚ H) := by ring
    _=_ := by rw [H_ode];ring
theorem al:0=0:=rfl
end
abbrev euler_Z : U4MapOddSeries.E Z=Z*H := U4MapKernelGF.X_Z_derivative
end
end U4MapFPSKernel
namespace U4MapAnnulusKernel
open PowerSeries U4MapDoubleSeries U4MapFPSKernel
noncomputable section
def rootEuler := U4MapGenericDoubleSeries.E (R := U4MapDoubleSeries.S)
mutual
theorem rootEuler_inZ (F : U4MapDoubleSeries.S) :
    rootEuler (inZ F)=inZ (U4MapOddSeries.E F) := by
  apply PowerSeries.ext
  intro n
  rw [rootEuler,U4MapGenericDoubleSeries.coeff_E,inZ,PowerSeries.coeff_map,
    PowerSeries.coeff_map,U4MapOddSeries.coeff_E]
  simp only [map_mul,map_natCast]
theorem af:0=0:=rfl
end
abbrev rootEuler_inW (F : U4MapDoubleSeries.S) : rootEuler (inW F)=0 :=
  U4MapGenericDoubleSeries.E_C F
abbrev rootEuler_mul (F G : B) : rootEuler (F*G)=rootEuler F*G+F*rootEuler G :=
  U4MapGenericDoubleSeries.E_mul F G
abbrev rootEuler_sq (F : B) : rootEuler (F^2)=2*F*rootEuler F := by
  rw [pow_two,rootEuler_mul]
  ring
mutual
theorem rootEuler_annulus_kernel :
    (1-inZ Z*inW Z)^2*rootEuler annulus=
      2*(1-inZ Z*inW Z)*inZ Z*inW Z*inZ U4MapFPSKernel.H*annulus+
        (4*(inZ (PowerSeries.X : U4MapDoubleSeries.S))^2*(inZ U4MapFPSKernel.H)^2+
          inZ U4MapFPSKernel.H)*(1-inZ Z*inW Z)^2*annulus := by
  have he := congrArg rootEuler annulus_closed_kernel
  simp only [rootEuler_mul,rootEuler_sq,map_sub,Derivation.map_one_eq_zero,
    rootEuler_inZ,rootEuler_inW,euler_H,euler_Z,map_mul inZ,map_pow inZ,map_ofNat,
    zero_mul,mul_zero,zero_add,add_zero] at he
  linear_combination he-(4*(inZ (PowerSeries.X : U4MapDoubleSeries.S))^2*
    (inZ U4MapFPSKernel.H)^2+inZ U4MapFPSKernel.H)*annulus_closed_kernel
theorem ag:0=0:=rfl
end
end
end U4MapAnnulusKernel
namespace U4MapFieldKernels
noncomputable section
variable {R : Type} [Field R]
mutual
theorem annulus_value (u v hu hv A : R) (hD : 1-u*v ≠ 0)
    (hA : (1-u*v)^2*A=hu*hv*u*v) :
    A=hu*hv*u*v/(1-u*v)^2 := by
  apply (eq_div_iff (pow_ne_zero 2 hD)).mpr
  linear_combination hA
theorem aa:0=0:=rfl
end
mutual
theorem annulus_euler_value (u v x hu A EA : R) (hD : 1-u*v ≠ 0)
    (hE : (1-u*v)^2*EA=2*(1-u*v)*u*v*hu*A+
      (4*x^2*hu^2+hu)*(1-u*v)^2*A) :
    EA=A*(4*x^2*hu^2+hu*(1+u*v)/(1-u*v)) := by
  have hE1 : (1-u*v)*EA=(4*x^2*hu^2*(1-u*v)+hu*(1+u*v))*A := by
    apply mul_left_cancel₀ hD
    linear_combination hE
  calc
    EA=((4*x^2*hu^2*(1-u*v)+hu*(1+u*v))*A)/(1-u*v) := by
      apply (eq_div_iff hD).mpr
      linear_combination hE1
    _=A*(4*x^2*hu^2+hu*(1+u*v)/(1-u*v)) := by
      field_simp [hD]
theorem ab:0=0:=rfl
end
mutual
theorem merge_value (x y A B EB M : R) (hD : x-y ≠ 0)
    (hM : (x-y)^2*M=x^2*y*(x*A-y*B)-x*y^2*(x-y)*(B+EB)) :
    M=x^2*y*(x*A-y*B)/(x-y)^2-x*y^2*(B+EB)/(x-y) := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hD)
  field_simp [hD]
  linear_combination hM
theorem ac:0=0:=rfl
end
end
end U4MapFieldKernels
namespace U4MapPolynomialTerms
noncomputable section
variable {I J : Type} {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
def ringEval (L : Terms I) (f : I → A) : A :=
  (L.map (fun t => algebraMap ℚ A t.1*f t.2)).sum
mutual
theorem ringEval_append (L M : Terms I) (f : I → A) :
    ringEval (L++M) f=ringEval L f+ringEval M f := by
  simp only [ringEval,List.map_append,List.sum_append]
theorem bc:0=0:=rfl
end
mutual
theorem ringEval_rename (L : Terms I) (r : I → J) (f : J → A) :
    ringEval (rename r L) f=ringEval L (fun i => f (r i)) := by
  simp only [ringEval,rename,List.map_map,Function.comp_def]
theorem bd:0=0:=rfl
end
mutual
theorem ringEval_tensor (L : Terms I) (M : Terms J) (f : I → A) (g : J → A) :
    ringEval (tensor L M) (fun p => f p.1*g p.2)=ringEval L f*ringEval M g := by
  induction L with
  | nil => simp [tensor,ringEval]
  | cons t L ih =>
    change ringEval ((M.map (fun s => (t.1*s.1,(t.2,s.2))))++tensor L M) (fun p => f p.1*g p.2)=_
    rw [ringEval_append,ih]
    have he : ringEval (M.map (fun s => (t.1*s.1,(t.2,s.2)))) (fun p => f p.1*g p.2)=
        algebraMap ℚ A t.1*f t.2*ringEval M g := by
      clear ih
      induction M with
      | nil => simp [ringEval]
      | cons s M ihM =>
        simp only [ringEval,List.map_cons,List.sum_cons,map_mul] at *
        rw [ihM]
        ring
    rw [he]
    change _=(algebraMap ℚ A t.1*f t.2+ringEval L f)*ringEval M g
    ring
theorem be:0=0:=rfl
end
mutual
theorem ringEval_linear (L : Terms I) (T : A →ₗ[ℚ] B) (f : I → A) :
    T (ringEval L f)=ringEval L (fun i => T (f i)) := by
  have hs (c : ℚ) (x : A) : T (algebraMap ℚ A c*x)=algebraMap ℚ B c*T x := by
    simpa only [Algebra.smul_def,RingHom.id_apply] using T.map_smul c x
  induction L with
  | nil => simp [ringEval]
  | cons t L ih =>
    change T (algebraMap ℚ A t.1*f t.2+ringEval L f)=_
    rw [map_add,hs,ih]
    rfl
theorem bf:0=0:=rfl
end
end
end U4MapPolynomialTerms
namespace U4MapRootSeries
open Polynomial PowerSeries U4MapPolynomialTerms U4MapOddSeries U4MapDressingKernel
noncomputable section
variable {I : Type} [Fintype I]
mutual
theorem rootSeries_ringEval (e : Bool) (L : Terms (Option I → ℕ)) (b : I → ℚ) :
    rootSeries e L b=ringEval L (fun m => PowerSeries.C (∏ i,(b i^2)^m (some i))*
      seriesMap e (Polynomial.X^m none)) := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    change PowerSeries.C (t.1*(∏ i,(b i^2)^t.2 (some i)))*seriesMap e (Polynomial.X^t.2 none)+
      rootSeries e L b=algebraMap ℚ (PowerSeries ℚ) t.1*
        (PowerSeries.C (∏ i,(b i^2)^t.2 (some i))*seriesMap e (Polynomial.X^t.2 none))+
          ringEval L (fun m => PowerSeries.C (∏ i,(b i^2)^m (some i))*seriesMap e (Polynomial.X^m none))
    rw [ih,map_mul]
    simp only [PowerSeries.algebraMap_apply,Algebra.algebraMap_self,RingHom.id_apply]
    ring
theorem ak:0=0:=rfl
end
mutual
theorem dressed_rootSeries_ringEval (e : Bool) (L : Terms (Option I → ℕ)) (b : I → ℚ) :
    dress (rootSeries e L b)=ringEval L (fun m => PowerSeries.C (∏ i,(b i^2)^m (some i))*
      dress (seriesMap e (Polynomial.X^m none))) := by
  rw [rootSeries_ringEval]
  change dressLinear (ringEval L _) = _
  rw [ringEval_linear]
  apply congrArg (ringEval L)
  funext m
  exact dress_C_mul _ _
theorem al:0=0:=rfl
end
mutual
theorem pairDiagonal_ringEval (e f : Bool) (L : Terms (Option (Option I) → ℕ)) (b : I → ℚ) :
    pairDiagonal e f L b=ringEval L (fun m => PowerSeries.C (∏ i,(b i^2)^m (some (some i)))*
      dress (seriesMap e (Polynomial.X^m none))*dress (seriesMap f (Polynomial.X^m (some none)))) := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    simp only [pairDiagonal,ringEval,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,map_mul]
    simp only [PowerSeries.algebraMap_apply,Algebra.algebraMap_self,RingHom.id_apply]
    ring
theorem am:0=0:=rfl
end
end
end U4MapRootSeries
namespace U4MapTailTransform
noncomputable section
variable {I R : Type} [AddCommGroup R]
mutual
theorem transform_irrel {fi₁ fi₂ : Fintype I} {di₁ di₂ : DecidableEq I}
    {m₁ m₂ : Module ℚ R} (n : I → ℕ) (F : (I → ℕ) → R) :
    @transform I fi₁ di₁ R inferInstance m₁ n F=
      @transform I fi₂ di₂ R inferInstance m₂ n F := by
  have hf : fi₁=fi₂ := Subsingleton.elim _ _
  have hd : di₁=di₂ := Subsingleton.elim _ _
  have hm : m₁=m₂ := Subsingleton.elim _ _
  cases hf
  cases hd
  cases hm
  rfl
theorem am:0=0:=rfl
end
end
end U4MapTailTransform
namespace U4MapRootSeries
open Polynomial PowerSeries U4MapPolynomialTerms U4MapPolynomialOperators U4MapPolynomialIndex
  U4MapOddSeries U4MapDressingKernel
noncomputable section
mutual
theorem split_tail_powers (A : Index) (S : Finset A.Tail)
    (m : (Option S → ℕ) × (Option {i : A.Tail // i ∉ S} → ℕ)) (b : A.Tail → ℚ) :
    (∏ i : A.Tail,(b i^2)^(splitExponent A S m) (some (some i)))=
      (∏ i : S,(b i.val^2)^m.1 (some i))*
        (∏ i : {i : A.Tail // i ∉ S},(b i.val^2)^m.2 (some i)) := by
  classical
  let f := fun i : A.Tail => (b i^2)^(splitExponent A S m) (some (some i))
  have h := (Equiv.sumCompl (fun i : A.Tail => i ∈ S)).prod_comp f
  rw [Fintype.prod_sum_type] at h
  rw [← h]
  apply congrArg₂ (·*·)
  · apply Finset.prod_congr rfl
    intro i hi
    simp only [f,Equiv.sumCompl_apply_inl,splitExponent,dif_pos i.2]
  · apply Finset.prod_congr rfl
    intro i hi
    simp only [f,Equiv.sumCompl_apply_inr,splitExponent,dif_neg i.2]
theorem an:0=0:=rfl
end
mutual
theorem pairDiagonal_split (A : Index) (S : Finset A.Tail) (e f : Bool)
    (L : Terms (Option S → ℕ)) (M : Terms (Option {i : A.Tail // i ∉ S} → ℕ))
    (b : A.Tail → ℚ) :
    pairDiagonal e f (rename (splitExponent A S) (tensor L M)) b=
      dress (rootSeries e L (fun i => b i.val))*dress (rootSeries f M (fun i => b i.val)) := by
  rw [pairDiagonal_ringEval,ringEval_rename]
  have he : (fun m : (Option S → ℕ) × (Option {i : A.Tail // i ∉ S} → ℕ) =>
      PowerSeries.C (∏ i,(b i^2)^(splitExponent A S m) (some (some i)))*
        dress (seriesMap e (Polynomial.X^(splitExponent A S m) none))*
        dress (seriesMap f (Polynomial.X^(splitExponent A S m) (some none))))=
      (fun m => (PowerSeries.C (∏ i : S,(b i.val^2)^m.1 (some i))*
        dress (seriesMap e (Polynomial.X^m.1 none)))*
        (PowerSeries.C (∏ i : {i : A.Tail // i ∉ S},(b i.val^2)^m.2 (some i))*
          dress (seriesMap f (Polynomial.X^m.2 none)))) := by
    funext m
    rw [split_tail_powers,map_mul]
    simp only [splitExponent]
    ring
  rw [he,ringEval_tensor L M
    (fun m : Option S → ℕ => PowerSeries.C (∏ i : S,(b i.val^2)^m (some i))*
      dress (seriesMap e (Polynomial.X^m none)))
    (fun m : Option {i : A.Tail // i ∉ S} → ℕ =>
      PowerSeries.C (∏ i : {i : A.Tail // i ∉ S},(b i.val^2)^m (some i))*
        dress (seriesMap f (Polynomial.X^m none))),
    ← dressed_rootSeries_ringEval,← dressed_rootSeries_ringEval]
theorem ao:0=0:=rfl
end
end
end U4MapRootSeries
namespace U4MapCandidateRoot
open Polynomial PowerSeries U4MapPolynomialTerms U4MapPolynomialOperators U4MapPolynomialIndex
  U4MapPolynomialParity U4MapRootSeries U4MapDressingKernel U4MapFPSKernel
noncomputable section
set_option maxHeartbeats 600000 in
set_option maxRecDepth 8192 in
mutual
theorem lift_split (A : Index) (S : Finset A.Tail) (g1 g2 : ℕ)
    (F : Family (left A S g1)) (G : Family (right A S g2)) (n : A.Tail → ℕ) :
    lift A (fun σ => splitTerms A S (leftSector σ S none) (rightSector σ S none)
      (F (leftSector σ S)) (G (rightSector σ S))) n=
        PowerSeries.X^2*U4MapFPSKernel.H*
          (lift (left A S g1) F (fun i => n i.val)*lift (right A S g2) G (fun i => n i.val)) := by
  classical
  change ((Option S → Bool) → Terms (Option S → ℕ)) at F
  change ((Option {i : A.Tail // i ∉ S} → Bool) → Terms (Option {i : A.Tail // i ∉ S} → ℕ)) at G
  have hp (b : A.Tail → ℕ) :
      dress (rootSeries (sector b none)
        (splitTerms A S (leftSector (sector b) S none) (rightSector (sector b) S none)
          (F (leftSector (sector b) S)) (G (rightSector (sector b) S))) (fun i => (b i : ℚ)))=
        PowerSeries.X^2*U4MapFPSKernel.H*
          (dress (rootSeries (sector (fun i : S => b i.val) none)
              (F (sector (fun i : S => b i.val))) (fun i => (b i.val : ℚ)))*
            dress (rootSeries (sector (fun i : {i : A.Tail // i ∉ S} => b i.val) none)
              (G (sector (fun i : {i : A.Tail // i ∉ S} => b i.val))) (fun i => (b i.val : ℚ)))) := by
    rw [← split_xor (sector b) (sector_even b) S]
    unfold U4MapPolynomialOperators.splitTerms
    rw [dressed_bind_triple,pairDiagonal_split]
    simp only [sector_left,sector_right]
  unfold lift
  dsimp only [left,right]
  have hf : (fun b => dress (rootSeries (sector b none)
      (splitTerms A S (leftSector (sector b) S none) (rightSector (sector b) S none)
        (F (leftSector (sector b) S)) (G (rightSector (sector b) S))) (fun i => (b i : ℚ))))=
      (fun b => PowerSeries.X^2*U4MapFPSKernel.H*
        (dress (rootSeries (sector (fun i : S => b i.val) none)
          (F (sector (fun i : S => b i.val))) (fun i => (b i.val : ℚ)))*
         dress (rootSeries (sector (fun i : {i : A.Tail // i ∉ S} => b i.val) none)
          (G (sector (fun i : {i : A.Tail // i ∉ S} => b i.val))) (fun i => (b i.val : ℚ))))) :=
    funext hp
  rw [hf]
  have ht := U4MapTailTransform.transform_linear_map n
    (LinearMap.mulLeft ℚ (PowerSeries.X^2*U4MapFPSKernel.H))
    (fun b : A.Tail → ℕ =>
      dress (rootSeries (sector (fun i : S => b i.val) none)
        (F (sector (fun i : S => b i.val))) (fun i => (b i.val : ℚ)))*
      dress (rootSeries (sector (fun i : {i : A.Tail // i ∉ S} => b i.val) none)
        (G (sector (fun i : {i : A.Tail // i ∉ S} => b i.val))) (fun i => (b i.val : ℚ))))
  simp only [LinearMap.mulLeft_apply] at ht
  rw [← ht]
  have hs := U4MapTailTransform.transform_partition n S
    (fun b : S → ℕ => dress (rootSeries (sector b none) (F (sector b)) (fun i => (b i : ℚ))))
    (fun b : {i : A.Tail // i ∉ S} → ℕ => dress (rootSeries (sector b none) (G (sector b)) (fun i => (b i : ℚ))))
  have hh := congrArg (fun f : PowerSeries ℚ => PowerSeries.X^2*U4MapFPSKernel.H*f) hs
  apply hh.trans
  apply congrArg (fun f : PowerSeries ℚ => PowerSeries.X^2*U4MapFPSKernel.H*f)
  apply congrArg₂ (·*·)
  · apply U4MapTailTransform.transform_irrel
  · apply U4MapTailTransform.transform_irrel
theorem ai:0=0:=rfl
end
end
end U4MapCandidateRoot
namespace U4MapAnnulusKernel
open PowerSeries U4MapDoubleSeries U4MapDoubleDressing U4MapFPSKernel
noncomputable section
mutual
theorem partnerEuler_annulus_kernel :
    (1-inZ Z*inW Z)^2*innerEuler annulus=
      2*(1-inZ Z*inW Z)*inZ Z*inW Z*inW U4MapFPSKernel.H*annulus+
        (4*(inW (PowerSeries.X : U4MapDoubleSeries.S))^2*(inW U4MapFPSKernel.H)^2+
          inW U4MapFPSKernel.H)*(1-inZ Z*inW Z)^2*annulus := by
  have hs (F : B) : innerEuler (F^2)=2*F*innerEuler F := by
    rw [pow_two,innerEuler_mul]
    ring
  have he := congrArg innerEuler annulus_closed_kernel
  simp only [innerEuler_mul,hs,map_sub,innerEuler_one,innerEuler_inZ,innerEuler_inW,
    euler_H,euler_Z,map_mul inW,map_pow inW,map_ofNat,
    zero_mul,mul_zero,zero_add,add_zero] at he
  linear_combination he-(4*(inW (PowerSeries.X : U4MapDoubleSeries.S))^2*
    (inW U4MapFPSKernel.H)^2+inW U4MapFPSKernel.H)*annulus_closed_kernel
theorem ah:0=0:=rfl
end
end
end U4MapAnnulusKernel
namespace U4MapPlanarThreeField
variable {R : Type} [Field R]
noncomputable section
def x (u : R) : R := u/(1+u^2)
def h (u : R) : R := (1+u^2)/(1-u^2)
def a (u v : R) : R := h u*h v*u*v/(1-u*v)^2
def ea (u v : R) : R := a u v*(4*(x u)^2*(h u)^2+h u*(1+u*v)/(1-u*v))
def merge (u v w : R) : R :=
  (x u)^2*x v*(x u*a u w-x v*a v w)/(x u-x v)^2-
    x u*(x v)^2*(a v w+ea v w)/(x u-x v)
def three (u v w : R) : R :=
  2*x u*x v*x w*(x u+x v+x w+4*x u*x v*x w)*(h u)^3*(h v)^3*(h w)^3
mutual
theorem difference (u v : R) (hup : 1+u^2 ≠ 0) (hvp : 1+v^2 ≠ 0) :
    x u-x v=(u-v)*(1-u*v)/((1+u^2)*(1+v^2)) := by
  unfold x
  field_simp [hup,hvp]
  ring
theorem aa:0=0:=rfl
end
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
mutual
theorem three_identity (u v w : R)
    (hup : 1+u^2 ≠ 0) (hum : 1-u^2 ≠ 0)
    (hvp : 1+v^2 ≠ 0) (hvm : 1-v^2 ≠ 0)
    (hwp : 1+w^2 ≠ 0) (hwm : 1-w^2 ≠ 0)
    (huv : 1-u*v ≠ 0) (huw : 1-u*w ≠ 0) (hvw : 1-v*w ≠ 0)
    (hduv : u-v ≠ 0) (hduw : u-w ≠ 0) :
    three u v w/h u=merge u v w+merge u w v+2*(x u)^2*a u v*a u w := by
  unfold three merge ea a
  rw [difference u v hup hvp,difference u w hup hwp]
  unfold x h
  field_simp [hup,hum,hvp,hvm,hwp,hwm,huv,huw,hvw,hduv,hduw]
  ring
theorem ab:0=0:=rfl
end
end
end U4MapPlanarThreeField
namespace U4MapPlanarThreeField
noncomputable section
variable {R : Type} [CommRing R] [IsDomain R]
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
mutual
theorem domain_identity (x₁ x₂ x₃ u v w h₁ h₂ h₃ A₁₂ A₁₃ A₂₃ E₂ E₃ M₂ M₃ : R)
    (hp₁ : 1+u^2 ≠ 0) (hm₁ : 1-u^2 ≠ 0)
    (hp₂ : 1+v^2 ≠ 0) (hm₂ : 1-v^2 ≠ 0)
    (hp₃ : 1+w^2 ≠ 0) (hm₃ : 1-w^2 ≠ 0)
    (h₁₂ : 1-u*v ≠ 0) (h₁₃ : 1-u*w ≠ 0) (h₂₃ : 1-v*w ≠ 0)
    (hd₂ : x₁-x₂ ≠ 0) (hd₃ : x₁-x₃ ≠ 0)
    (hx₁ : x₁*(1+u^2)=u) (hx₂ : x₂*(1+v^2)=v) (hx₃ : x₃*(1+w^2)=w)
    (hh₁ : (1-u^2)*h₁=1+u^2) (hh₂ : (1-v^2)*h₂=1+v^2)
    (hh₃ : (1-w^2)*h₃=1+w^2)
    (ha₁₂ : (1-u*v)^2*A₁₂=h₁*h₂*u*v)
    (ha₁₃ : (1-u*w)^2*A₁₃=h₁*h₃*u*w)
    (ha₂₃ : (1-v*w)^2*A₂₃=h₂*h₃*v*w)
    (he₂ : (1-v*w)^2*E₂=2*(1-v*w)*v*w*h₂*A₂₃+
      (4*x₂^2*h₂^2+h₂)*(1-v*w)^2*A₂₃)
    (he₃ : (1-v*w)^2*E₃=2*(1-v*w)*v*w*h₃*A₂₃+
      (4*x₃^2*h₃^2+h₃)*(1-v*w)^2*A₂₃)
    (hM₂ : (x₁-x₂)^2*M₂=x₁^2*x₂*(x₁*A₁₃-x₂*A₂₃)-
      x₁*x₂^2*(x₁-x₂)*(A₂₃+E₂))
    (hM₃ : (x₁-x₃)^2*M₃=x₁^2*x₃*(x₁*A₁₂-x₃*A₂₃)-
      x₁*x₃^2*(x₁-x₃)*(A₂₃+E₃)) :
    2*x₁*x₂*x₃*(x₁+x₂+x₃+4*x₁*x₂*x₃)*h₁^3*h₂^3*h₃^3=
      h₁*(M₂+M₃+2*x₁^2*A₁₂*A₁₃) := by
  let φ : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hinj : Function.Injective φ := IsFractionRing.injective R (FractionRing R)
  have hn (r : R) (hr : r ≠ 0) : φ r ≠ 0 := fun h => hr (hinj (by simpa using h))
  have xp₁ : x (φ u)=φ x₁ := by
    apply (div_eq_iff (by simpa using hn _ hp₁)).mpr
    simpa only [map_mul,map_add,map_one,map_pow] using (congrArg φ hx₁).symm
  have xp₂ : x (φ v)=φ x₂ := by
    apply (div_eq_iff (by simpa using hn _ hp₂)).mpr
    simpa only [map_mul,map_add,map_one,map_pow] using (congrArg φ hx₂).symm
  have xp₃ : x (φ w)=φ x₃ := by
    apply (div_eq_iff (by simpa using hn _ hp₃)).mpr
    simpa only [map_mul,map_add,map_one,map_pow] using (congrArg φ hx₃).symm
  have hpH₁ : h (φ u)=φ h₁ := by
    apply (div_eq_iff (by simpa using hn _ hm₁)).mpr
    simpa only [map_mul,map_sub,map_add,map_one,map_pow,mul_comm] using (congrArg φ hh₁).symm
  have hpH₂ : h (φ v)=φ h₂ := by
    apply (div_eq_iff (by simpa using hn _ hm₂)).mpr
    simpa only [map_mul,map_sub,map_add,map_one,map_pow,mul_comm] using (congrArg φ hh₂).symm
  have hpH₃ : h (φ w)=φ h₃ := by
    apply (div_eq_iff (by simpa using hn _ hm₃)).mpr
    simpa only [map_mul,map_sub,map_add,map_one,map_pow,mul_comm] using (congrArg φ hh₃).symm
  have a₁₂ : a (φ u) (φ v)=φ A₁₂ := by
    unfold a
    rw [hpH₁,hpH₂]
    symm
    apply U4MapFieldKernels.annulus_value
    · simpa using hn _ h₁₂
    · simpa only [map_sub,map_one,map_mul,map_pow] using congrArg φ ha₁₂
  have a₁₃ : a (φ u) (φ w)=φ A₁₃ := by
    unfold a
    rw [hpH₁,hpH₃]
    symm
    apply U4MapFieldKernels.annulus_value
    · simpa using hn _ h₁₃
    · simpa only [map_sub,map_one,map_mul,map_pow] using congrArg φ ha₁₃
  have a₂₃ : a (φ v) (φ w)=φ A₂₃ := by
    unfold a
    rw [hpH₂,hpH₃]
    symm
    apply U4MapFieldKernels.annulus_value
    · simpa using hn _ h₂₃
    · simpa only [map_sub,map_one,map_mul,map_pow] using congrArg φ ha₂₃
  have a₃₂ : a (φ w) (φ v)=φ A₂₃ := by simpa only [a,mul_comm,mul_left_comm,mul_assoc] using a₂₃
  have e₂ : ea (φ v) (φ w)=φ E₂ := by
    unfold ea
    rw [a₂₃,xp₂,hpH₂]
    symm
    apply U4MapFieldKernels.annulus_euler_value
    · simpa using hn _ h₂₃
    · simpa only [map_sub,map_one,map_mul,map_pow,map_add,map_ofNat] using congrArg φ he₂
  have e₃ : ea (φ w) (φ v)=φ E₃ := by
    unfold ea
    rw [a₃₂,xp₃,hpH₃]
    symm
    apply U4MapFieldKernels.annulus_euler_value
    · simpa only [map_sub,map_one,map_mul,mul_comm] using hn _ h₂₃
    · simpa only [map_sub,map_one,map_mul,map_pow,map_add,map_ofNat,mul_comm,mul_left_comm,mul_assoc] using congrArg φ he₃
  have m₂ : merge (φ u) (φ v) (φ w)=φ M₂ := by
    unfold merge
    rw [xp₁,xp₂,a₁₃,a₂₃,e₂]
    symm
    apply U4MapFieldKernels.merge_value
    · simpa using hn _ hd₂
    · simpa only [map_sub,map_one,map_mul,map_pow,map_add] using congrArg φ hM₂
  have m₃ : merge (φ u) (φ w) (φ v)=φ M₃ := by
    unfold merge
    rw [xp₁,xp₃,a₁₂,a₃₂,e₃]
    symm
    apply U4MapFieldKernels.merge_value
    · simpa using hn _ hd₃
    · simpa only [map_sub,map_one,map_mul,map_pow,map_add] using congrArg φ hM₃
  have duv : φ u-φ v ≠ 0 := by
    intro he
    have he' := congrArg x (sub_eq_zero.mp he)
    rw [xp₁,xp₂] at he'
    exact hn _ hd₂ (by simpa only [map_sub] using sub_eq_zero.mpr he')
  have duw : φ u-φ w ≠ 0 := by
    intro he
    have he' := congrArg x (sub_eq_zero.mp he)
    rw [xp₁,xp₃] at he'
    exact hn _ hd₃ (by simpa only [map_sub] using sub_eq_zero.mpr he')
  have he := three_identity (φ u) (φ v) (φ w)
    (by simpa using hn _ hp₁) (by simpa using hn _ hm₁)
    (by simpa using hn _ hp₂) (by simpa using hn _ hm₂)
    (by simpa using hn _ hp₃) (by simpa using hn _ hm₃)
    (by simpa using hn _ h₁₂) (by simpa using hn _ h₁₃) (by simpa using hn _ h₂₃) duv duw
  have hnH : φ h₁ ≠ 0 := by
    intro he
    have hh := congrArg φ hh₁
    simp only [map_mul,map_sub,map_one,map_pow,he,mul_zero] at hh
    exact hn _ hp₁ (by simpa using hh.symm)
  rw [hpH₁,m₂,m₃,a₁₂,a₁₃] at he
  have he' := (div_eq_iff hnH).mp he
  apply hinj
  simpa only [three,xp₁,xp₂,xp₃,hpH₁,hpH₂,hpH₃,map_mul,map_add,map_pow,map_ofNat,mul_comm] using he'
theorem ac:0=0:=rfl
end
end
end U4MapPlanarThreeField
namespace U4MapGenericDoubleSeries
open PowerSeries
noncomputable section
variable {R : Type} [CommRing R]
mutual
theorem coeff2_mul (F G : B R) (n m : ℕ) :
    coeff2 n m (F*G)=∑ a ∈ Finset.range (n+1),∑ b ∈ Finset.range (m+1),
      coeff2 a b F*coeff2 (n-a) (m-b) G := by
  rw [coeff2,PowerSeries.coeff_mul,map_sum]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => PowerSeries.coeff m (PowerSeries.coeff a F*PowerSeries.coeff b G)) n]
  apply Finset.sum_congr rfl
  intro a ha
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun b c => PowerSeries.coeff b (PowerSeries.coeff a F)*PowerSeries.coeff c (PowerSeries.coeff (n-a) G)) m]
  rfl
theorem av:0=0:=rfl
end
def transposeFun (F : B R) : B R :=
  PowerSeries.mk (fun n => PowerSeries.mk (fun m => coeff2 m n F))
mutual
theorem coeff2_transposeFun (F : B R) (n m : ℕ) :
    coeff2 n m (transposeFun F)=coeff2 m n F := by simp only [coeff2,transposeFun,PowerSeries.coeff_mk]
theorem ax:0=0:=rfl
end
def transpose : B R →+* B R where
  toFun := transposeFun
  map_one' := by
    apply ext
    intro n m
    rw [coeff2_transposeFun]
    by_cases hn : n=0 <;> by_cases hm : m=0 <;> simp [coeff2,hn,hm]
  map_zero' := by apply ext;intro n m;simp [transposeFun,coeff2]
  map_add' F G := by apply ext;intro n m;simp [transposeFun,coeff2]
  map_mul' F G := by
    apply ext
    intro n m
    rw [coeff2_transposeFun,coeff2_mul,coeff2_mul]
    simp only [coeff2_transposeFun]
    rw [Finset.sum_comm]
abbrev coeff2_transpose (F : B R) (n m : ℕ) :
    coeff2 n m (transpose F)=coeff2 m n F := coeff2_transposeFun F n m
mutual
theorem transpose_inZ (F : S R) : transpose (inZ F)=inW F := by
  apply ext
  intro n m
  rw [coeff2_transpose,coeff2_inZ,coeff2_inW]
theorem ay:0=0:=rfl
end
mutual
theorem transpose_inW (F : S R) : transpose (inW F)=inZ F := by
  apply ext
  intro n m
  rw [coeff2_transpose,coeff2_inW,coeff2_inZ]
theorem ba:0=0:=rfl
end
end
end U4MapGenericDoubleSeries
namespace U4MapTripleSeries
open PowerSeries U4MapFPSKernel
noncomputable section
abbrev S := PowerSeries ℚ
abbrev B := PowerSeries S
abbrev T := PowerSeries B
abbrev transpose_inZ (F : S) : U4MapGenericDoubleSeries.transpose (U4MapDoubleSeries.inZ F)=
    U4MapDoubleSeries.inW F := U4MapGenericDoubleSeries.transpose_inZ F
abbrev transpose_inW (F : S) : U4MapGenericDoubleSeries.transpose (U4MapDoubleSeries.inW F)=
    U4MapDoubleSeries.inZ F := U4MapGenericDoubleSeries.transpose_inW F
abbrev coeff2_transpose (F : B) (n m : ℕ) :
    U4MapDoubleSeries.coeff2 n m (U4MapGenericDoubleSeries.transpose F)=
      U4MapDoubleSeries.coeff2 m n F := U4MapGenericDoubleSeries.coeff2_transpose F n m
def xy : B →+* T := PowerSeries.map U4MapDoubleSeries.inZ
def xz : B →+* T := U4MapGenericDoubleSeries.inZ
def yz : B →+* T := PowerSeries.C
def x : S →+* T := xz.comp U4MapDoubleSeries.inZ
def y : S →+* T := yz.comp U4MapDoubleSeries.inZ
def z : S →+* T := yz.comp U4MapDoubleSeries.inW
def swapYZ : T →+* T := PowerSeries.map U4MapGenericDoubleSeries.transpose
mutual
theorem coeff3_swapYZ (F : T) (a b c : ℕ) :
    PowerSeries.coeff c (PowerSeries.coeff b (PowerSeries.coeff a (swapYZ F)))=
      PowerSeries.coeff b (PowerSeries.coeff c (PowerSeries.coeff a F)) := by
  rw [swapYZ,PowerSeries.coeff_map]
  exact U4MapGenericDoubleSeries.coeff2_transpose _ _ _
theorem aa:0=0:=rfl
end
mutual
theorem xy_inZ (F : S) : xy (U4MapDoubleSeries.inZ F)=x F := by
  apply PowerSeries.ext
  intro n
  simp only [xy,x,RingHom.comp_apply,xz,U4MapGenericDoubleSeries.inZ,
    U4MapDoubleSeries.inZ,PowerSeries.coeff_map,PowerSeries.map_C]
theorem ab:0=0:=rfl
end
mutual
theorem xy_inW (F : S) : xy (U4MapDoubleSeries.inW F)=y F := by
  simp only [xy,U4MapDoubleSeries.inW,PowerSeries.map_C,y,yz,RingHom.comp_apply]
theorem ac:0=0:=rfl
end
abbrev xz_inZ (F : S) : xz (U4MapDoubleSeries.inZ F)=x F := rfl
mutual
theorem xz_inW (F : S) : xz (U4MapDoubleSeries.inW F)=z F := by
  simp only [xz,U4MapGenericDoubleSeries.inZ,U4MapDoubleSeries.inW,PowerSeries.map_C,
    z,yz,RingHom.comp_apply]
theorem ad:0=0:=rfl
end
abbrev yz_inZ (F : S) : yz (U4MapDoubleSeries.inZ F)=y F := rfl
abbrev yz_inW (F : S) : yz (U4MapDoubleSeries.inW F)=z F := rfl
mutual
theorem swap_x (F : S) : swapYZ (x F)=x F := by
  apply PowerSeries.ext
  intro n
  apply U4MapDoubleSeries.ext
  intro m k
  simp only [U4MapDoubleSeries.coeff2,swapYZ,x,xz,RingHom.comp_apply,
    U4MapGenericDoubleSeries.inZ,U4MapDoubleSeries.inZ,PowerSeries.coeff_map]
  change U4MapGenericDoubleSeries.coeff2 m k
    (U4MapGenericDoubleSeries.transpose (PowerSeries.C (PowerSeries.C (PowerSeries.coeff n F))))=_
  rw [U4MapGenericDoubleSeries.coeff2_transpose]
  by_cases hm : m=0 <;> by_cases hk : k=0 <;> simp [U4MapGenericDoubleSeries.coeff2,PowerSeries.coeff_C,hm,hk]
theorem ae:0=0:=rfl
end
mutual
theorem swap_y (F : S) : swapYZ (y F)=z F := by
  simp only [swapYZ,y,z,yz,RingHom.comp_apply,PowerSeries.map_C]
  exact congrArg PowerSeries.C (transpose_inZ F)
theorem af:0=0:=rfl
end
mutual
theorem swap_xz (F : B) : swapYZ (xz F)=xy F := by
  apply PowerSeries.ext
  intro n
  simp only [swapYZ,xz,xy,U4MapGenericDoubleSeries.inZ,PowerSeries.coeff_map]
  change U4MapGenericDoubleSeries.transpose (U4MapGenericDoubleSeries.inW (PowerSeries.coeff n F))=_
  rw [U4MapGenericDoubleSeries.transpose_inW]
  rfl
theorem ag:0=0:=rfl
end
mutual
theorem swap_yz (F : B) : swapYZ (yz F)=yz (U4MapGenericDoubleSeries.transpose F) := by
  simp only [swapYZ,yz,PowerSeries.map_C]
theorem ah:0=0:=rfl
end
mutual
theorem transpose_annulus : U4MapGenericDoubleSeries.transpose U4MapAnnulusKernel.annulus=
    U4MapAnnulusKernel.annulus := by
  have h := congrArg U4MapGenericDoubleSeries.transpose U4MapAnnulusKernel.annulus_closed_kernel
  simp only [map_mul,map_pow,map_sub,map_one,transpose_inZ,transpose_inW] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 U4MapDoubleMerge.changed_geometric_ne)
  linear_combination h-U4MapAnnulusKernel.annulus_closed_kernel
theorem ai:0=0:=rfl
end
mutual
theorem x_X : x (PowerSeries.X : S)=(PowerSeries.X : T) := by
  simp [x,xz,U4MapGenericDoubleSeries.inZ,U4MapDoubleSeries.inZ]
theorem aj:0=0:=rfl
end
mutual
theorem y_X : y (PowerSeries.X : S)=PowerSeries.C (PowerSeries.X : B) := by
  simp [y,yz,U4MapDoubleSeries.inZ]
theorem ak:0=0:=rfl
end
abbrev z_X : z (PowerSeries.X : S)=PowerSeries.C (PowerSeries.C (PowerSeries.X : S)) := rfl
mutual
theorem spectral_H : (1-Z^2)*U4MapFPSKernel.H=1+Z^2 := by
  rw [U4MapKernelSpectral.H_identity]
  have h := U4MapKernelSpectral.Jz_unit
  linear_combination (1+Z^2)*h
theorem al:0=0:=rfl
end
end
end U4MapTripleSeries
namespace U4MapAnnulusKernel
open PowerSeries U4MapDoubleSeries
noncomputable section
mutual
theorem coeff2_rootEuler (F : B) (n m : ℕ) :
    coeff2 n m (rootEuler F)=(n : ℚ)*coeff2 n m F := by
  rw [coeff2,rootEuler,U4MapGenericDoubleSeries.coeff_E]
  have hn : (n : U4MapDoubleSeries.S)=PowerSeries.C (n : ℚ) := by simp
  rw [hn,PowerSeries.coeff_C_mul]
  rfl
theorem ai:0=0:=rfl
end
mutual
theorem transpose_rootEuler (F : B) :
    U4MapGenericDoubleSeries.transpose (rootEuler F)=
      U4MapDoubleDressing.innerEuler (U4MapGenericDoubleSeries.transpose F) := by
  apply U4MapDoubleSeries.ext
  intro n m
  change U4MapGenericDoubleSeries.coeff2 n m
    (U4MapGenericDoubleSeries.transpose (rootEuler F))=_
  rw [U4MapGenericDoubleSeries.coeff2_transpose]
  change U4MapDoubleSeries.coeff2 m n (rootEuler F)=_
  rw [coeff2_rootEuler,U4MapDoubleDressing.coeff2_innerEuler,U4MapTripleSeries.coeff2_transpose]
theorem aj:0=0:=rfl
end
end
end U4MapAnnulusKernel
namespace U4MapTripleSeries
open PowerSeries U4MapFPSKernel U4MapAnnulusKernel
noncomputable section
def augmentation : T →+* ℚ := PowerSeries.constantCoeff.comp
  (PowerSeries.constantCoeff.comp PowerSeries.constantCoeff)
mutual
theorem augmentation_x (F : S) : augmentation (x F)=PowerSeries.constantCoeff F := by
  simp [augmentation,x,xz,U4MapGenericDoubleSeries.inZ,U4MapDoubleSeries.inZ,
    ← PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_map,PowerSeries.coeff_C]
theorem am:0=0:=rfl
end
mutual
theorem augmentation_y (F : S) : augmentation (y F)=PowerSeries.constantCoeff F := by
  simp [augmentation,y,yz,U4MapDoubleSeries.inZ,
    ← PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_map,PowerSeries.coeff_C]
theorem an:0=0:=rfl
end
mutual
theorem augmentation_z (F : S) : augmentation (z F)=PowerSeries.constantCoeff F := by
  simp [augmentation,z,yz,U4MapDoubleSeries.inW]
theorem ao:0=0:=rfl
end
mutual
theorem nz_of_augmentation (F : T) (h : augmentation F ≠ 0) : F ≠ 0 := by
  intro hF
  exact h (by rw [hF,map_zero])
theorem ap:0=0:=rfl
end
mutual
theorem spectral_ne :
    1+(x Z)^2 ≠ 0 ∧ 1-(x Z)^2 ≠ 0 ∧
    1+(y Z)^2 ≠ 0 ∧ 1-(y Z)^2 ≠ 0 ∧
    1+(z Z)^2 ≠ 0 ∧ 1-(z Z)^2 ≠ 0 ∧
    1-x Z*y Z ≠ 0 ∧ 1-x Z*z Z ≠ 0 ∧ 1-y Z*z Z ≠ 0 := by
  repeat' constructor
  all_goals apply nz_of_augmentation
  all_goals simp only [map_add,map_sub,map_one,map_pow,map_mul,
    augmentation_x,augmentation_y,augmentation_z,Z_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,zero_mul]
  all_goals norm_num
theorem aq:0=0:=rfl
end
mutual
theorem x_y_ne : x (PowerSeries.X : S)-y (PowerSeries.X : S) ≠ 0 := by
  rw [x_X,y_X]
  intro he
  have hc := congrArg (PowerSeries.coeff 1) he
  simp at hc
theorem ar:0=0:=rfl
end
mutual
theorem x_z_ne : x (PowerSeries.X : S)-z (PowerSeries.X : S) ≠ 0 := by
  rw [x_X,z_X]
  intro he
  have hc := congrArg (PowerSeries.coeff 1) he
  simp at hc
theorem as:0=0:=rfl
end
def mergeY : T := U4MapGenericDoubleSeries.innerEuler
  (U4MapGenericDoubleSeries.DD ((PowerSeries.X : B)^2*annulus))
def mergeZ : T := swapYZ mergeY
def threeModel : T :=
  2*x (PowerSeries.X : S)*y (PowerSeries.X : S)*z (PowerSeries.X : S)*
    (x (PowerSeries.X : S)+y (PowerSeries.X : S)+z (PowerSeries.X : S)+
      4*x (PowerSeries.X : S)*y (PowerSeries.X : S)*z (PowerSeries.X : S))*
        (x U4MapFPSKernel.H)^3*(y U4MapFPSKernel.H)^3*(z U4MapFPSKernel.H)^3
mutual
theorem mergeY_kernel :
    (x (PowerSeries.X : S)-y (PowerSeries.X : S))^2*mergeY=
      (x (PowerSeries.X : S))^2*y (PowerSeries.X : S)*
        (x (PowerSeries.X : S)*xz annulus-y (PowerSeries.X : S)*yz annulus)-
      x (PowerSeries.X : S)*(y (PowerSeries.X : S))^2*
        (x (PowerSeries.X : S)-y (PowerSeries.X : S))*(yz annulus+yz (rootEuler annulus)) := by
  simpa only [mergeY,x_X,y_X,xz,yz,U4MapGenericDoubleSeries.z,U4MapGenericDoubleSeries.w,
    U4MapGenericDoubleSeries.inW,rootEuler] using U4MapGenericDoubleSeries.cleared_merge annulus
theorem au:0=0:=rfl
end
mutual
theorem mergeZ_kernel :
    (x (PowerSeries.X : S)-z (PowerSeries.X : S))^2*mergeZ=
      (x (PowerSeries.X : S))^2*z (PowerSeries.X : S)*
        (x (PowerSeries.X : S)*xy annulus-z (PowerSeries.X : S)*yz annulus)-
      x (PowerSeries.X : S)*(z (PowerSeries.X : S))^2*
        (x (PowerSeries.X : S)-z (PowerSeries.X : S))*
          (yz annulus+yz (U4MapDoubleDressing.innerEuler annulus)) := by
  have h := congrArg swapYZ mergeY_kernel
  simpa only [map_mul,map_sub,map_add,map_pow,swap_x,swap_y,swap_xz,swap_yz,
    transpose_rootEuler,transpose_annulus,mergeZ] using h
theorem av:0=0:=rfl
end
mutual
theorem threeModel_equation : threeModel=x U4MapFPSKernel.H*
    (mergeY+mergeZ+2*(x (PowerSeries.X : S))^2*xy annulus*xz annulus) := by
  obtain ⟨hp₁,hm₁,hp₂,hm₂,hp₃,hm₃,h₁₂,h₁₃,h₂₃⟩ := spectral_ne
  apply U4MapPlanarThreeField.domain_identity
    (x (PowerSeries.X : S)) (y (PowerSeries.X : S)) (z (PowerSeries.X : S))
    (x Z) (y Z) (z Z) (x U4MapFPSKernel.H) (y U4MapFPSKernel.H) (z U4MapFPSKernel.H)
    (xy annulus) (xz annulus) (yz annulus) (yz (rootEuler annulus))
    (yz (U4MapDoubleDressing.innerEuler annulus)) mergeY mergeZ
    hp₁ hm₁ hp₂ hm₂ hp₃ hm₃ h₁₂ h₁₃ h₂₃ x_y_ne x_z_ne
  · simpa only [map_mul,map_add,map_one,map_pow] using congrArg x Z_quadratic.symm
  · simpa only [map_mul,map_add,map_one,map_pow] using congrArg y Z_quadratic.symm
  · simpa only [map_mul,map_add,map_one,map_pow] using congrArg z Z_quadratic.symm
  · simpa only [map_mul,map_sub,map_add,map_one,map_pow] using congrArg x spectral_H
  · simpa only [map_mul,map_sub,map_add,map_one,map_pow] using congrArg y spectral_H
  · simpa only [map_mul,map_sub,map_add,map_one,map_pow] using congrArg z spectral_H
  · simpa only [map_mul,map_sub,map_one,map_pow,xy_inZ,xy_inW] using congrArg xy annulus_closed_kernel
  · simpa only [map_mul,map_sub,map_one,map_pow,xz_inZ,xz_inW] using congrArg xz annulus_closed_kernel
  · simpa only [map_mul,map_sub,map_one,map_pow,yz_inZ,yz_inW] using congrArg yz annulus_closed_kernel
  · simpa only [map_mul,map_sub,map_add,map_one,map_pow,map_ofNat,yz_inZ,yz_inW] using congrArg yz rootEuler_annulus_kernel
  · simpa only [map_mul,map_sub,map_add,map_one,map_pow,map_ofNat,yz_inZ,yz_inW] using congrArg yz partnerEuler_annulus_kernel
  · exact mergeY_kernel
  · exact mergeZ_kernel
theorem ax:0=0:=rfl
end
end
end U4MapTripleSeries
namespace U4MapActualRootSeries
noncomputable section
variable {I : Type}
mutual
theorem countAt_irrel {fi₁ fi₂ : Fintype I} {di₁ di₂ : DecidableEq I} (g a : ℕ) (n : I → ℕ) :
    @countAt I fi₁ di₁ g a n=@countAt I fi₂ di₂ g a n := by
  have hf : fi₁=fi₂ := Subsingleton.elim _ _
  have hd : di₁=di₂ := Subsingleton.elim _ _
  cases hf
  cases hd
  rfl
theorem as:0=0:=rfl
end
mutual
theorem series_irrel {fi₁ fi₂ : Fintype I} {di₁ di₂ : DecidableEq I} (g : ℕ) (n : I → ℕ) :
    @series I fi₁ di₁ g n=@series I fi₂ di₂ g n := by
  have hf : fi₁=fi₂ := Subsingleton.elim _ _
  have hd : di₁=di₂ := Subsingleton.elim _ _
  cases hf
  cases hd
  rfl
theorem au:0=0:=rfl
end
end
end U4MapActualRootSeries
namespace U4MapActualRootSeries
open Equiv PowerSeries U4MapDoubleSeries U4MapDoubleDressing U4MapFPSKernel U4MapAnnulusKernel
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
mutual
theorem series_card_one (n : I → ℕ) (hc : Fintype.card I=1) (i : I) :
    series 0 n=slice (n i) annulus := by
  let e : I ≃ Fin 1 := Fintype.equivOfCardEq (by simpa using hc)
  have hn : n=(fun _ : I => n i) := by
    funext j
    apply congrArg n
    exact e.injective (Subsingleton.elim _ _)
  rw [hn]
  have h := series_reindex e 0 (fun _ : Fin 1 => n i)
  rw [series_planar_annulus] at h
  exact h
theorem av:0=0:=rfl
end
mutual
theorem series_singleton (n : I → ℕ) (i : I) :
    series 0 (fun j : ({i} : Finset I) => n j.val)=slice (n i) annulus := by
  exact series_card_one (fun j : ({i} : Finset I) => n j.val)
    (by simp only [Fintype.card_coe,Finset.card_singleton]) ⟨i,by simp⟩
theorem ax:0=0:=rfl
end
mutual
theorem series_not_singleton (g : ℕ) (n : I → ℕ) (i : I) :
    series g (fun j : {j : I // j ∉ ({i} : Finset I)} => n j.val)=
      series g (fun j : {j : I // j ≠ i} => n j.val) := by
  let e : {j : I // j ∉ ({i} : Finset I)} ≃ {j : I // j ≠ i} :=
    Equiv.subtypeEquivRight (fun j => by simp)
  exact series_reindex e g (fun j => n j.val)
theorem ay:0=0:=rfl
end
mutual
theorem series_erase (g : ℕ) (n : I → ℕ) (i : I) :
    series g (fun j : (Finset.univ.erase i : Finset I) => n j.val)=
      series g (fun j : {j : I // j ≠ i} => n j.val) := by
  let e : (Finset.univ.erase i : Finset I) ≃ {j : I // j ≠ i} :=
    Equiv.subtypeEquivRight (fun j => by simp)
  exact series_reindex e g (fun j => n j.val)
theorem ba:0=0:=rfl
end
mutual
theorem series_not_erase (n : I → ℕ) (i : I) :
    series 0 (fun j : {j : I // j ∉ (Finset.univ.erase i : Finset I)} => n j.val)=
      slice (n i) annulus := by
  have hc : Fintype.card {j : I // j ∉ (Finset.univ.erase i : Finset I)}=1 := by simp
  exact series_card_one _ hc ⟨i,by simp⟩
theorem bb:0=0:=rfl
end
set_option maxHeartbeats 600000 in
abbrev series_univ (g : ℕ) (n : I → ℕ) :
    series g (fun i : (Finset.univ : Finset I) => n i.val)=series g n :=
  series_reindex (Equiv.subtypeUnivEquiv (fun i : I => Finset.mem_univ i)) g n
abbrev series_not_empty (g : ℕ) (n : I → ℕ) :
    series g (fun i : {i : I // i ∉ (∅ : Finset I)} => n i.val)=series g n :=
  series_reindex (Equiv.subtypeUnivEquiv (fun i : I => Finset.notMem_empty i)) g n
end
end U4MapActualRootSeries
namespace U4MapActualSplit
open Equiv PowerSeries U4MapPolynomialIndex U4MapSplitPartition U4MapActualRootSeries
  U4MapDoubleSeries U4MapDoubleDressing U4MapFPSKernel U4MapAnnulusKernel
noncomputable section
def splitTerm (A : Index) (n : A.Tail → ℕ) (T : Splits A) : U4MapDoubleSeries.S :=
  series T.2.val (fun i : T.1 => n i.val)*
    series (A.genus-T.2.val) (fun i : {i : A.Tail // i ∉ T.1} => n i.val)
mutual
theorem splitSeries_sum (A : Index) (n : A.Tail → ℕ) :
    splitSeries A.genus n=∑ T : Splits A,splitTerm A n T := by
  unfold splitSeries
  simp_rw [← Fin.sum_univ_eq_sum_range]
  rw [Fintype.sum_prod_type (splitTerm A n)]
  rfl
theorem aa:0=0:=rfl
end
mutual
theorem term_discL (A : Index) (n : A.Tail → ℕ) :
    splitTerm A n (∅,0)=Disk*series A.genus n := by
  letI : IsEmpty (∅ : Finset A.Tail) := ⟨fun i => Finset.notMem_empty i.val i.2⟩
  simp only [splitTerm,Fin.val_zero,Nat.sub_zero]
  rw [series_planar_empty,series_not_empty]
theorem ab:0=0:=rfl
end
mutual
theorem term_discR (A : Index) (n : A.Tail → ℕ) :
    splitTerm A n (Finset.univ,Fin.last A.genus)=series A.genus n*Disk := by
  letI : IsEmpty {i : A.Tail // i ∉ (Finset.univ : Finset A.Tail)} :=
    ⟨fun i => i.2 (Finset.mem_univ i.val)⟩
  simp only [splitTerm,Fin.val_last,Nat.sub_self]
  rw [series_univ,series_planar_empty]
theorem ac:0=0:=rfl
end
mutual
theorem term_annL (A : Index) (n : A.Tail → ℕ) (i : A.Tail) :
    splitTerm A n ({i},0)=slice (n i) annulus*
      series A.genus (fun j : {j : A.Tail // j ≠ i} => n j.val) := by
  simp only [splitTerm,Fin.val_zero,Nat.sub_zero]
  rw [series_singleton,series_not_singleton]
theorem ad:0=0:=rfl
end
mutual
theorem term_annR (A : Index) (n : A.Tail → ℕ) (i : A.Tail) :
    splitTerm A n (Finset.univ.erase i,Fin.last A.genus)=
      series A.genus (fun j : {j : A.Tail // j ≠ i} => n j.val)*slice (n i) annulus := by
  simp only [splitTerm,Fin.val_last,Nat.sub_self]
  rw [series_erase,series_not_erase]
theorem ae:0=0:=rfl
end
def stableSum (A : Index) (n : A.Tail → ℕ) : U4MapDoubleSeries.S :=
  ∑ T : Splits A,if Stable A T then splitTerm A n T else 0
mutual
theorem splitSeries_partition (A : Index) (n : A.Tail → ℕ) (hs : 3 ≤ rank A)
    (h03 : ¬(A.genus=0 ∧ Fintype.card A.Tail=2)) :
    splitSeries A.genus n=2*Disk*series A.genus n+
      2*(∑ i : A.Tail,slice (n i) annulus*
        series A.genus (fun j : {j : A.Tail // j ≠ i} => n j.val))+stableSum A n := by
  rw [splitSeries_sum,sum_splits A hs h03]
  simp only [term_discL,term_discR,term_annL,term_annR]
  have ha : (∑ i : A.Tail,series A.genus (fun j : {j : A.Tail // j ≠ i} => n j.val)*slice (n i) annulus)=
      ∑ i : A.Tail,slice (n i) annulus*series A.genus (fun j : {j : A.Tail // j ≠ i} => n j.val) := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [ha]
  change _=_+_+(∑ T : Splits A,if Stable A T then splitTerm A n T else 0)
  ring
theorem af:0=0:=rfl
end
mutual
theorem actual_reduced_equation (A : Index) (n : A.Tail → ℕ) (hs : 3 ≤ rank A)
    (h03 : ¬(A.genus=0 ∧ Fintype.card A.Tail=2)) :
    series A.genus n=U4MapFPSKernel.H*((∑ i : A.Tail,mergeSeries A.genus n i)+
      PowerSeries.X^2*(handleSeries A.genus n+
        2*(∑ i : A.Tail,slice (n i) annulus*
          series A.genus (fun j : {j : A.Tail // j ≠ i} => n j.val))+stableSum A n)) := by
  have hδ : ¬(A.genus=0 ∧ Fintype.card A.Tail=0) := by
    intro ⟨hg,hc⟩
    dsimp only [rank] at hs
    omega
  have h := series_equation A.genus n
  rw [if_neg hδ,zero_add,splitSeries_partition A n hs h03] at h
  apply catalan_linear_solve
  linear_combination h
theorem ag:0=0:=rfl
end
end
end U4MapActualSplit
namespace U4MapTripleSeries
open PowerSeries U4MapDoubleSeries U4MapDoubleDressing
noncomputable section
def coeff3 (a b c : ℕ) (F : T) : ℚ :=
  PowerSeries.coeff c (PowerSeries.coeff b (PowerSeries.coeff a F))
def slice3 (b c : ℕ) : T →ₗ[ℚ] S where
  toFun F := PowerSeries.mk (fun a => coeff3 a b c F)
  map_add' F G := by ext a;simp [coeff3]
  map_smul' q F := by ext a;simp [coeff3,PowerSeries.coeff_smul]
mutual
theorem coeff_slice3 (a b c : ℕ) (F : T) :
    PowerSeries.coeff a (slice3 b c F)=coeff3 a b c F := by
  change PowerSeries.coeff a (PowerSeries.mk (fun k => coeff3 k b c F))=_
  rw [PowerSeries.coeff_mk]
theorem ay:0=0:=rfl
end
mutual
theorem slice3_x_mul (b c : ℕ) (F : S) (G : T) :
    slice3 b c (x F*G)=F*slice3 b c G := by
  apply PowerSeries.ext
  intro a
  rw [coeff_slice3,PowerSeries.coeff_mul]
  unfold coeff3
  rw [PowerSeries.coeff_mul,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [x,xz,RingHom.comp_apply,U4MapGenericDoubleSeries.inZ,
    U4MapDoubleSeries.inZ,PowerSeries.coeff_map]
  rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,coeff_slice3]
  rfl
theorem ba:0=0:=rfl
end
mutual
theorem coeff2_tensor (F G : S) (b c : ℕ) :
    U4MapDoubleSeries.coeff2 b c (U4MapDoubleSeries.inZ F*U4MapDoubleSeries.inW G)=
      PowerSeries.coeff b F*PowerSeries.coeff c G := by
  simp only [U4MapDoubleSeries.coeff2,U4MapDoubleSeries.inZ,U4MapDoubleSeries.inW,
    PowerSeries.coeff_mul_C,PowerSeries.coeff_map,PowerSeries.coeff_C_mul]
theorem bb:0=0:=rfl
end
mutual
theorem slice3_tensor (F G : B) (b c : ℕ) :
    slice3 b c (xy F*xz G)=slice b F*slice c G := by
  apply PowerSeries.ext
  intro a
  rw [coeff_slice3,PowerSeries.coeff_mul]
  unfold coeff3
  rw [PowerSeries.coeff_mul,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [xy,xz,U4MapGenericDoubleSeries.inZ,PowerSeries.coeff_map,coeff_slice]
  exact coeff2_tensor _ _ _ _
theorem bc:0=0:=rfl
end
mutual
theorem slice3_swapYZ (F : T) (b c : ℕ) : slice3 b c (swapYZ F)=slice3 c b F := by
  apply PowerSeries.ext
  intro a
  rw [coeff_slice3,coeff_slice3]
  exact coeff3_swapYZ F a b c
theorem bd:0=0:=rfl
end
mutual
theorem slice3_DD_Euler (F : B) (b c : ℕ) :
    slice3 b c (U4MapGenericDoubleSeries.innerEuler
      (U4MapGenericDoubleSeries.DD ((PowerSeries.X : B)^2*F)))=
        slice b (U4MapDoubleDressing.innerEuler
          (U4MapDoubleSeries.DD ((PowerSeries.X : S)^2*slice c F))) := by
  apply PowerSeries.ext
  intro a
  rw [coeff_slice3,coeff_slice,U4MapDoubleDressing.coeff2_innerEuler,U4MapDoubleSeries.coeff2_DD]
  unfold coeff3
  rw [U4MapGenericDoubleSeries.coeff_innerEuler,U4MapGenericDoubleSeries.coeff_E]
  have hb : (b : S)=PowerSeries.C (b : ℚ) := by simp
  rw [hb,PowerSeries.coeff_C_mul]
  change (b : ℚ)*PowerSeries.coeff c
    (U4MapGenericDoubleSeries.coeff2 a b (U4MapGenericDoubleSeries.DD ((PowerSeries.X : B)^2*F)))=_
  rw [U4MapGenericDoubleSeries.coeff2_DD]
  by_cases hab : a=0 ∨ b=0
  · simp [hab]
  · simp only [if_neg hab]
    by_cases hn : 2 ≤ a+b
    · rw [PowerSeries.coeff_X_pow_mul',if_pos hn,PowerSeries.coeff_X_pow_mul',if_pos hn,coeff_slice]
      rfl
    · rw [PowerSeries.coeff_X_pow_mul',if_neg hn,PowerSeries.coeff_X_pow_mul',if_neg hn,map_zero,mul_zero]
theorem be:0=0:=rfl
end
abbrev slice3_mergeY (b c : ℕ) :
    slice3 b c mergeY=slice b (U4MapDoubleDressing.innerEuler
      (U4MapDoubleSeries.DD ((PowerSeries.X : S)^2*slice c U4MapAnnulusKernel.annulus))) :=
  slice3_DD_Euler _ _ _
mutual
theorem slice3_mergeZ (b c : ℕ) :
    slice3 b c mergeZ=slice c (U4MapDoubleDressing.innerEuler
      (U4MapDoubleSeries.DD ((PowerSeries.X : S)^2*slice b U4MapAnnulusKernel.annulus))) := by
  rw [mergeZ,slice3_swapYZ,slice3_mergeY]
theorem bf:0=0:=rfl
end
mutual
theorem threeModel_slice_equation (b c : ℕ) :
    slice3 b c threeModel=U4MapFPSKernel.H*(slice3 b c mergeY+slice3 b c mergeZ+
      2*PowerSeries.X^2*slice b U4MapAnnulusKernel.annulus*slice c U4MapAnnulusKernel.annulus) := by
  have h := congrArg (slice3 b c) threeModel_equation
  have ht : 2*(x (PowerSeries.X : S))^2*xy U4MapAnnulusKernel.annulus*xz U4MapAnnulusKernel.annulus=
      x (2*PowerSeries.X^2)*(xy U4MapAnnulusKernel.annulus*xz U4MapAnnulusKernel.annulus) := by
    simp only [map_mul,map_pow,map_ofNat]
    ring
  rw [ht,slice3_x_mul,map_add,map_add,slice3_x_mul,slice3_tensor] at h
  linear_combination h
theorem bg:0=0:=rfl
end
end
end U4MapTripleSeries
namespace U4MapActualRootSeries
open Equiv PowerSeries U4MapDoubleSeries U4MapDoubleDressing U4MapFPSKernel U4MapAnnulusKernel
  U4MapTripleSeries
noncomputable section
def degrees2 (b c : ℕ) (i : Fin 2) : ℕ := if i=0 then b else c
mutual
theorem series_without_two0 (b c : ℕ) :
    series 0 (fun i : {i : Fin 2 // i ≠ 0} => degrees2 b c i.val)=slice c annulus := by
  have hc : Fintype.card {i : Fin 2 // i ≠ 0}=1 := by
    simpa using Fintype.card_subtype_compl (fun i : Fin 2 => i=0)
  have h := series_card_one (fun i : {i : Fin 2 // i ≠ 0} => degrees2 b c i.val) hc ⟨1,by decide⟩
  simpa only [degrees2,show (1 : Fin 2) ≠ 0 by decide,ite_false] using h
theorem bc:0=0:=rfl
end
mutual
theorem series_without_two1 (b c : ℕ) :
    series 0 (fun i : {i : Fin 2 // i ≠ 1} => degrees2 b c i.val)=slice b annulus := by
  have hc : Fintype.card {i : Fin 2 // i ≠ 1}=1 := by
    simpa using Fintype.card_subtype_compl (fun i : Fin 2 => i=1)
  have h := series_card_one (fun i : {i : Fin 2 // i ≠ 1} => degrees2 b c i.val) hc ⟨0,by decide⟩
  simpa only [degrees2,ite_true] using h
theorem bd:0=0:=rfl
end
mutual
theorem sum_finsets_two {R : Type} [AddCommMonoid R] (F : Finset (Fin 2) → R) :
    (∑ S,F S)=F ∅+F {0}+F {1}+F Finset.univ := by
  classical
  have h : (Finset.univ : Finset (Finset (Fin 2)))={∅,{0},{1},Finset.univ} := by decide
  rw [h,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_singleton]
  ac_rfl
theorem be:0=0:=rfl
end
mutual
theorem splitSeries_three (b c : ℕ) :
    splitSeries 0 (degrees2 b c)=2*Disk*series 0 (degrees2 b c)+
      2*slice b annulus*slice c annulus := by
  letI : IsEmpty (∅ : Finset (Fin 2)) := ⟨fun i => Finset.notMem_empty i.val i.2⟩
  letI : IsEmpty {i : Fin 2 // i ∉ (Finset.univ : Finset (Fin 2))} :=
    ⟨fun i => i.2 (Finset.mem_univ i.val)⟩
  rw [splitSeries,sum_finsets_two]
  simp only [Nat.zero_add,Finset.sum_range_one,Nat.sub_self]
  rw [series_planar_empty (fun i : (∅ : Finset (Fin 2)) => degrees2 b c i.val),
    series_not_empty 0 (degrees2 b c),
    series_singleton (degrees2 b c) 0,series_not_singleton 0 (degrees2 b c) 0,
    series_singleton (degrees2 b c) 1,series_not_singleton 0 (degrees2 b c) 1,
    series_univ 0 (degrees2 b c),
    series_planar_empty (fun i : {i : Fin 2 // i ∉ (Finset.univ : Finset (Fin 2))} => degrees2 b c i.val),
    series_without_two0,series_without_two1]
  simp only [degrees2,ite_true,show (1 : Fin 2) ≠ 0 by decide,ite_false]
  ring
theorem bf:0=0:=rfl
end
mutual
theorem mergeSeries_three0 (b c : ℕ) :
    mergeSeries 0 (degrees2 b c) 0=slice3 b c mergeY := by
  rw [mergeSeries,series_without_two0,slice3_mergeY]
  rfl
theorem bg:0=0:=rfl
end
mutual
theorem mergeSeries_three1 (b c : ℕ) :
    mergeSeries 0 (degrees2 b c) 1=slice3 b c mergeZ := by
  rw [mergeSeries,series_without_two1,slice3_mergeZ]
  simp only [degrees2,show (1 : Fin 2) ≠ 0 by decide,ite_false]
theorem bh:0=0:=rfl
end
mutual
theorem series_planar_three (b c : ℕ) :
    series 0 (degrees2 b c)=slice3 b c threeModel := by
  have h := series_equation 0 (degrees2 b c)
  have hδ : ¬((0 : ℕ)=0 ∧ Fintype.card (Fin 2)=0) := by simp
  rw [if_neg hδ,zero_add,Fin.sum_univ_two,mergeSeries_three0,mergeSeries_three1,
    handleSeries,if_pos rfl,zero_add,splitSeries_three] at h
  have h' : series 0 (degrees2 b c)=2*PowerSeries.X^2*Disk*series 0 (degrees2 b c)+
      (slice3 b c mergeY+slice3 b c mergeZ+2*PowerSeries.X^2*slice b annulus*slice c annulus) := by
    linear_combination h
  rw [catalan_linear_solve _ _ h',threeModel_slice_equation]
theorem bi:0=0:=rfl
end
end
end U4MapActualRootSeries
namespace U4MapDoubleDressing
open PowerSeries U4MapDoubleSeries U4MapDressingKernel U4MapDoubleMerge U4MapFPSKernel
noncomputable section
mutual
theorem dress2_add (F G : B) : dress2 (F+G)=dress2 F+dress2 G := by
  simp only [dress2_factor,map_add]
  ring
theorem bo:0=0:=rfl
end
abbrev dress2_zero : dress2 (0 : B)=0 := by simp [dress2_factor]
mutual
theorem dress2_tensor (F G : U4MapDoubleSeries.S) :
    dress2 (inZ F*inW G)=inZ (dress F)*inW (dress G) := by
  simp only [dress2_factor,map_mul subst2,subst2_inZ,subst2_inW,
    dress,map_mul inZ,map_mul inW]
  ring
theorem bp:0=0:=rfl
end
end
end U4MapDoubleDressing
namespace U4MapRootSeries
open Polynomial PowerSeries U4MapPolynomialTerms U4MapPolynomialEvaluation U4MapOddSeries
  U4MapDoubleSeries U4MapDoubleDressing U4MapDressingKernel
noncomputable section
variable {I : Type} [Fintype I]
def pairRaw (e f : Bool) (L : Terms (Option (Option I) → ℕ)) (b : I → ℚ) : B :=
  (L.map (fun t => inZ (PowerSeries.C (t.1*(∏ i,(b i^2)^t.2 (some (some i))))*
      seriesMap e (Polynomial.X^t.2 none))*
    inW (seriesMap f (Polynomial.X^t.2 (some none))))).sum
mutual
theorem pairDressed_eq (e f : Bool) (L : Terms (Option (Option I) → ℕ)) (b : I → ℚ) :
    pairDressed e f L b=dress2 (pairRaw e f L b) := by
  induction L with
  | nil => simp [pairRaw,pairDressed,dress2_zero]
  | cons t L ih =>
    change _+pairDressed e f L b=dress2 (_+pairRaw e f L b)
    rw [dress2_add,dress2_tensor,dress_C_mul,← ih]
theorem ap:0=0:=rfl
end
mutual
theorem coeff2_pairRaw (e f : Bool) (L : Terms (Option (Option I) → ℕ))
    (b : I → ℚ) (a k : ℕ) :
    coeff2 a k (pairRaw e f L b)=if k%2=(if f then 1 else 0) then
      (k : ℚ)*PowerSeries.coeff a (rootSeries e L (point (k : ℚ) b)) else 0 := by
  induction L with
  | nil => simp [pairRaw,rootSeries,coeff2]
  | cons t L ih =>
    change coeff2 a k (_+pairRaw e f L b)=_
    rw [U4MapDoubleSeries.coeff2_add,ih]
    rw [U4MapTripleSeries.coeff2_tensor,PowerSeries.coeff_C_mul,
      coeff_seriesMap f (Polynomial.X^t.2 (some none)) k]
    simp only [Polynomial.eval_pow,Polynomial.eval_X]
    by_cases hk : k%2=(if f then 1 else 0)
    · simp only [if_pos hk,rootSeries,List.map_cons,List.sum_cons,map_add,PowerSeries.coeff_C_mul,
        Fintype.prod_option,point]
      ring
    · simp only [if_neg hk,mul_zero,add_zero]
theorem aq:0=0:=rfl
end
end
end U4MapRootSeries
namespace U4MapCandidateRoot
open Polynomial PowerSeries U4MapPolynomialTerms U4MapPolynomialIndex U4MapPolynomialParity
  U4MapPolynomialOperators U4MapRootSeries U4MapDoubleSeries U4MapDoubleDressing U4MapDressingKernel
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
mutual
theorem sector_cons_root (k : ℕ) (b : I → ℕ) :
    sector (cons k b) none=Bool.xor (parityBit k) (sector b none) := by
  have h := congrFun (sector_cons k b) (some none)
  change parityBit k=Bool.xor (sector (cons k b) none) (sector b none) at h
  cases he : sector (cons k b) none <;> cases hk : parityBit k <;>
    cases hb : sector b none <;> simp_all
theorem aj:0=0:=rfl
end
mutual
theorem sector_cons_explicit (k : ℕ) (b : I → ℕ) :
    sector (cons k b)=handleSector (sector b) (Bool.xor (parityBit k) (sector b none)) := by
  rw [sector_cons,sector_cons_root]
theorem ak:0=0:=rfl
end
def pairSource (F : (Option (Option I) → Bool) → Terms (Option (Option I) → ℕ))
    (b : I → ℕ) : B :=
  pairDressed false (Bool.xor false (sector b none)) (F (handleSector (sector b) false)) (fun i => (b i : ℚ))+
    pairDressed true (Bool.xor true (sector b none)) (F (handleSector (sector b) true)) (fun i => (b i : ℚ))
def rawPairSource (F : (Option (Option I) → Bool) → Terms (Option (Option I) → ℕ))
    (b : I → ℕ) : B :=
  pairRaw false (Bool.xor false (sector b none)) (F (handleSector (sector b) false)) (fun i => (b i : ℚ))+
    pairRaw true (Bool.xor true (sector b none)) (F (handleSector (sector b) true)) (fun i => (b i : ℚ))
mutual
theorem pairSource_eq (F : (Option (Option I) → Bool) → Terms (Option (Option I) → ℕ)) (b : I → ℕ) :
    pairSource F b=dress2 (rawPairSource F b) := by
  rw [pairSource,rawPairSource,pairDressed_eq,pairDressed_eq,dress2_add]
theorem al:0=0:=rfl
end
mutual
theorem coeff2_rawPairSource (F : (Option (Option I) → Bool) → Terms (Option (Option I) → ℕ))
    (b : I → ℕ) (a k : ℕ) :
    coeff2 a k (rawPairSource F b)=(k : ℚ)*PowerSeries.coeff a
      (rootSeries (sector (cons k b) none) (F (sector (cons k b))) (point (k : ℚ) (fun i => (b i : ℚ)))) := by
  rw [rawPairSource,U4MapDoubleSeries.coeff2_add,coeff2_pairRaw,coeff2_pairRaw]
  simp only [sector_cons_root,sector_cons_explicit]
  by_cases hk : k%2=0
  · cases hb : sector b none <;> simp [hk,hb,parityBit,handleSector]
  · have hk1 : k%2=1 := by omega
    cases hb : sector b none <;> simp [hk,hk1,hb,parityBit,handleSector]
theorem am:0=0:=rfl
end
end
end U4MapCandidateRoot
namespace U4MapTailTransform
open Equiv U4MapKernelHeat
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {R : Type} [AddCommGroup R] [Module ℚ R]
mutual
theorem transform_reindex (e : I ≃ J) (n : J → ℕ) (F : (I → ℕ) → R) :
    transform (fun i => n (e i)) F=transform n (fun b => F (fun i => b (e i))) := by
  let E : Choices (fun i => n (e i)) ≃ Choices n := Equiv.piCongrLeft (fun j => Fin (n j+1)) e
  apply Fintype.sum_equiv E
  intro k
  have hw : weight (fun i => n (e i)) k=weight n (E k) := by
    have h := e.prod_comp (fun j => (((E k) j).val : ℚ)*K (n j) ((E k) j).val)
    simpa only [E,Equiv.piCongrLeft_apply_apply,weight] using h
  have hv : (fun i => values (E k) (e i))=values k := by
    funext i
    simp only [values,E,Equiv.piCongrLeft_apply_apply]
  change weight (fun i => n (e i)) k • F (values k)=weight n (E k) • F (fun i => values (E k) (e i))
  rw [hw,hv]
theorem an:0=0:=rfl
end
mutual
theorem transform_const_unique [Unique I] (n : ℕ) (F : (I → ℕ) → R) :
    transform (fun _ : I => n) F=∑ a : Fin (n+1),((a.val : ℚ)*K n a.val) • F (fun _ => a.val) := by
  let e : Choices (fun _ : I => n) ≃ Fin (n+1) :=
    ⟨fun k => k default,fun a _ => a,
      fun k => by funext i;exact congrArg k (Subsingleton.elim _ _),fun _ => rfl⟩
  apply Fintype.sum_equiv e
  intro k
  have hv : values k=(fun _ => (k default).val) := by
    funext i
    exact congrArg (fun i => (k i).val) (Subsingleton.elim _ _)
  simp only [weight,Fintype.prod_unique,hv]
  rfl
theorem ao:0=0:=rfl
end
end
end U4MapTailTransform
namespace U4MapCandidateRoot
open Polynomial PowerSeries U4MapPolynomialTerms U4MapPolynomialIndex U4MapPolynomialParity
  U4MapPolynomialOperators U4MapRootSeries U4MapOddSeries U4MapDressingKernel U4MapKernelHeat
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
def mode (e : Bool) : PowerSeries ℚ := dress (seriesMap e (1 : ℚ[X]))
mutual
theorem parityBit_eq (k : ℕ) (e : Bool) : parityBit k=e ↔ k%2=(if e then 1 else 0) := by
  have hk := Nat.mod_lt k (by decide : 0 < 2)
  cases e <;> by_cases he : k%2=0 <;> simp [parityBit,he] <;> omega
theorem an:0=0:=rfl
end
mutual
theorem mode_coeff (n : ℕ) (e : Bool) : PowerSeries.coeff n (mode e)=
    ∑ k ∈ Finset.range (n+1),if parityBit k=e then (k : ℚ)*K n k else 0 := by
  rw [mode,coeff_dress]
  apply Finset.sum_congr rfl
  intro k hk
  rw [coeff_seriesMap]
  by_cases he : parityBit k=e
  · rw [if_pos he,if_pos ((parityBit_eq k e).mp he)]
    simp
  · rw [if_neg he,if_neg (by simpa only [parityBit_eq] using he)]
    simp
theorem ao:0=0:=rfl
end
mutual
theorem parity_sum {R : Type} [AddCommGroup R] [Module ℚ R] (n : ℕ) (F : Bool → R) :
    (∑ k ∈ Finset.range (n+1),((k : ℚ)*K n k) • F (parityBit k))=
      PowerSeries.coeff n (mode false) • F false+PowerSeries.coeff n (mode true) • F true := by
  rw [mode_coeff,mode_coeff,Finset.sum_smul,Finset.sum_smul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  cases he : parityBit k <;> simp [he]
theorem ap:0=0:=rfl
end
mutual
theorem sector_none_reindex (e : I ≃ J) (b : J → ℕ) :
    sector (fun i => b (e i)) none=sector b none := by
  change parityBit (∑ i,flag (parityBit (b (e i))))=parityBit (∑ j,flag (parityBit (b j)))
  exact congrArg parityBit (e.sum_comp (fun j => flag (parityBit (b j))))
theorem aq:0=0:=rfl
end
def constantLift (n : I → ℕ) : PowerSeries ℚ :=
  U4MapTailTransform.transform n (fun b => mode (sector b none))
mutual
theorem constantLift_reindex (e : I ≃ J) (n : J → ℕ) :
    constantLift (fun i => n (e i))=constantLift n := by
  rw [constantLift,U4MapTailTransform.transform_reindex]
  apply U4MapTailTransform.transform_congr n
  intro b hb
  rw [sector_none_reindex]
theorem ar:0=0:=rfl
end
mutual
theorem rootSeries_constant (A : Index) (e : Bool) (b : A.Tail → ℚ) :
    rootSeries e (constantTerms A) b=seriesMap e (1 : ℚ[X]) := by
  simp [rootSeries,constantTerms]
theorem as:0=0:=rfl
end
mutual
theorem lift_constant (A : Index) (n : A.Tail → ℕ) :
    lift A (fun _ => constantTerms A) n=constantLift n := by
  simp only [lift,rootSeries_constant,constantLift,mode]
theorem au:0=0:=rfl
end
mutual
theorem sector_unique [Unique I] (b : I → ℕ) : sector b none=parityBit (b default) := by
  change parityBit (∑ i,flag (parityBit (b i)))=parityBit (b default)
  rw [Fintype.sum_unique]
  cases hb : parityBit (b default) <;> rfl
theorem av:0=0:=rfl
end
end
end U4MapCandidateRoot
namespace U4MapCandidateRoot
open Equiv Polynomial PowerSeries U4MapPolynomialParity U4MapRootSeries U4MapDressingKernel
  U4MapTailTransform
noncomputable section
mutual
theorem constantLift_option_one (b c : ℕ) :
    constantLift (cons b (fun _ : Fin 1 => c))=
      PowerSeries.coeff b (mode false) •
        (PowerSeries.coeff c (mode false) • mode false+PowerSeries.coeff c (mode true) • mode true)+
      PowerSeries.coeff b (mode true) •
        (PowerSeries.coeff c (mode false) • mode true+PowerSeries.coeff c (mode true) • mode false) := by
  have hi (a : ℕ) :
      transform (fun _ : Fin 1 => c) (fun bs => mode (sector (cons a bs) none))=
        PowerSeries.coeff c (mode false) • mode (Bool.xor (parityBit a) false)+
          PowerSeries.coeff c (mode true) • mode (Bool.xor (parityBit a) true) := by
    rw [transform_const_unique]
    rw [Fin.sum_univ_eq_sum_range (fun k => ((k : ℚ)*U4MapKernelHeat.K c k) •
      mode (sector (cons a (fun _ : Fin 1 => k)) none)) (c+1)]
    simp only [sector_cons_root,sector_unique]
    exact parity_sum c (fun e => mode (Bool.xor (parityBit a) e))
  unfold constantLift
  change transform (U4MapTailTransform.cons b (fun _ : Fin 1 => c)) _=_
  rw [transform_option]
  change (∑ a : Fin (b+1),((a.val : ℚ)*U4MapKernelHeat.K b a.val) •
    transform (fun _ : Fin 1 => c) (fun bs => mode (sector (cons a.val bs) none)))=_
  simp only [hi]
  rw [Fin.sum_univ_eq_sum_range (fun a => ((a : ℚ)*U4MapKernelHeat.K b a) •
    (PowerSeries.coeff c (mode false) • mode (Bool.xor (parityBit a) false)+
      PowerSeries.coeff c (mode true) • mode (Bool.xor (parityBit a) true))) (b+1)]
  have h := parity_sum b (fun e =>
    PowerSeries.coeff c (mode false) • mode (Bool.xor e false)+
      PowerSeries.coeff c (mode true) • mode (Bool.xor e true))
  simpa using h
theorem ax:0=0:=rfl
end
def fin2Option : Fin 2 ≃ Option (Fin 1) where
  toFun i := if i=0 then none else some 0
  invFun o := match o with | none => 0 | some _ => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv o := by
    cases o with
    | none => rfl
    | some i => fin_cases i;rfl
mutual
theorem constantLift_two (b c : ℕ) :
    constantLift (fun i : Fin 2 => if i=0 then b else c)=
      PowerSeries.coeff b (mode false) •
        (PowerSeries.coeff c (mode false) • mode false+PowerSeries.coeff c (mode true) • mode true)+
      PowerSeries.coeff b (mode true) •
        (PowerSeries.coeff c (mode false) • mode true+PowerSeries.coeff c (mode true) • mode false) := by
  have h := constantLift_reindex fin2Option (cons b (fun _ : Fin 1 => c))
  have hn : (fun i => cons b (fun _ : Fin 1 => c) (fin2Option i))=
      (fun i : Fin 2 => if i=0 then b else c) := by
    funext i
    fin_cases i <;> rfl
  rw [hn,constantLift_option_one] at h
  exact h
theorem ay:0=0:=rfl
end
end
end U4MapCandidateRoot
namespace U4MapTripleSeries
open PowerSeries U4MapDoubleSeries U4MapCandidateRoot U4MapDressingKernel
noncomputable section
mutual
theorem slice3_yz (b c : ℕ) (F : B) :
    slice3 b c (yz F)=PowerSeries.C (U4MapDoubleSeries.coeff2 b c F) := by
  apply PowerSeries.ext
  intro a
  by_cases ha : a=0
  · simp [coeff_slice3,coeff3,yz,ha,U4MapDoubleSeries.coeff2]
  · simp [coeff_slice3,coeff3,yz,PowerSeries.coeff_C,ha]
theorem bh:0=0:=rfl
end
mutual
theorem slice3_tensor3 (b c : ℕ) (F G H : S) :
    slice3 b c (x F*y G*z H)=
      (PowerSeries.coeff b G*PowerSeries.coeff c H) • F := by
  have h : y G*z H=yz (U4MapDoubleSeries.inZ G*U4MapDoubleSeries.inW H) := by
    rw [map_mul,yz_inZ,yz_inW]
  rw [mul_assoc,h,slice3_x_mul,slice3_yz,coeff2_tensor,PowerSeries.smul_eq_C_mul]
  ring
theorem bi:0=0:=rfl
end
mutual
theorem threeModel_modes : threeModel=
    x (mode false)*y (mode false)*z (mode false)+
    x (mode false)*y (mode true)*z (mode true)+
    x (mode true)*y (mode false)*z (mode true)+
    x (mode true)*y (mode true)*z (mode false) := by
  simp only [mode,U4MapStableBaseSeries.dressed_even_one,U4MapStableBaseSeries.dressed_odd_one,
    map_mul,map_pow,map_ofNat,threeModel]
  ring
theorem bj:0=0:=rfl
end
mutual
theorem constantLift_eq_three (b c : ℕ) :
    constantLift (fun i : Fin 2 => if i=0 then b else c)=slice3 b c threeModel := by
  rw [constantLift_two,threeModel_modes]
  simp only [map_add,slice3_tensor3,PowerSeries.smul_eq_C_mul,map_mul]
  ring
theorem bk:0=0:=rfl
end
end
end U4MapTripleSeries
namespace U4MapCandidateRoot
open Equiv PowerSeries U4MapPolynomialTerms U4MapPolynomialIndex U4MapPolynomialParity
  U4MapPolynomialOperators U4MapPolynomialFamily U4MapRootSeries U4MapDressingKernel
  U4MapActualRootSeries U4MapDoubleSeries U4MapFPSKernel U4MapStableBaseSeries U4MapTripleSeries
noncomputable section
mutual
theorem candidate03_constant (A : Index) (hg : A.genus=0) (hc : Fintype.card A.Tail=2)
    (n : A.Tail → ℕ) : candidate A n=constantLift n := by
  rw [candidate,← lift_constant]
  apply U4MapTailTransform.transform_congr n
  intro b hb
  have he := sector_even b
  rw [family_eq,step,if_neg (not_not.mpr he),if_pos ⟨hg,hc⟩]
theorem ba:0=0:=rfl
end
mutual
theorem actual_candidate03 (A : Index) (hg : A.genus=0) (hc : Fintype.card A.Tail=2)
    (n : A.Tail → ℕ) : series A.genus n=candidate A n := by
  rw [candidate03_constant A hg hc n,hg]
  let e : A.Tail ≃ Fin 2 := Fintype.equivOfCardEq (by simpa using hc)
  let b := n (e.symm 0)
  let c := n (e.symm 1)
  have hJ : (fun j : Fin 2 => n (e.symm j))=degrees2 b c := by
    funext j
    fin_cases j <;> rfl
  have hn : n=(fun i => degrees2 b c (e i)) := by
    funext i
    simpa only [e.symm_apply_apply] using congrFun hJ (e i)
  rw [hn,series_reindex e 0 (degrees2 b c),constantLift_reindex e (degrees2 b c),
    series_planar_three]
  exact (constantLift_eq_three b c).symm
theorem bb:0=0:=rfl
end
mutual
theorem actual_candidate11 (A : Index) (hg : A.genus=1) (hc : Fintype.card A.Tail=0)
    (n : A.Tail → ℕ) : series A.genus n=candidate A n := by
  letI : IsEmpty A.Tail := Fintype.card_eq_zero_iff.mp hc
  have hs (b : A.Tail → ℕ) : sector b=(fun _ => false) := by
    funext i
    cases i with
    | none => simp [sector,parityBit]
    | some i => exact isEmptyElim i
  rw [hg,series_empty 1 n,series_one_handle]
  unfold candidate lift
  rw [U4MapTailTransform.transform_empty,hs]
  exact (dressed_torus A hg hc (fun _ => 0)).symm
theorem bc:0=0:=rfl
end
end
end U4MapCandidateRoot
namespace U4MapCandidateRoot
open Polynomial PowerSeries U4MapPolynomialTerms U4MapRootSeries U4MapDoubleSeries
  U4MapDoubleDressing U4MapDressingKernel U4MapPolynomialIndex U4MapPolynomialOperators
  U4MapPolynomialParity U4MapFPSKernel
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
mutual
theorem slice_pairSource (F : (Option (Option I) → Bool) → Terms (Option (Option I) → ℕ))
    (b : I → ℕ) (m : ℕ) :
    slice m (pairSource F b)=∑ k ∈ Finset.range (m+1),((k : ℚ)*U4MapKernelHeat.K m k) •
      dress (rootSeries (sector (cons k b) none) (F (sector (cons k b)))
        (point (k : ℚ) (fun i => (b i : ℚ)))) := by
  apply PowerSeries.ext
  intro a
  rw [coeff_slice,pairSource_eq,coeff_dress2]
  simp only [map_sum,PowerSeries.coeff_smul,coeff_dress,coeff2_rawPairSource,smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  ring
theorem bd:0=0:=rfl
end
def pairLift (F : (Option (Option I) → Bool) → Terms (Option (Option I) → ℕ)) (n : I → ℕ) : B :=
  U4MapTailTransform.transform n (pairSource F)
mutual
theorem slice_pairLift (F : (Option (Option I) → Bool) → Terms (Option (Option I) → ℕ))
    (n : I → ℕ) (m : ℕ) :
    slice m (pairLift F n)=U4MapTailTransform.transform (U4MapTailTransform.cons m n)
      (fun bs => dress (rootSeries (sector bs none) (F (sector bs)) (fun i => (bs i : ℚ)))) := by
  rw [pairLift,U4MapTailTransform.transform_linear_map]
  simp only [slice_pairSource]
  rw [U4MapTailTransform.transform_option]
  rw [Fin.sum_univ_eq_sum_range (fun k => ((k : ℚ)*U4MapKernelHeat.K m k) •
    U4MapTailTransform.transform n (fun b => dress (rootSeries
      (sector (U4MapTailTransform.cons k b) none) (F (sector (U4MapTailTransform.cons k b)))
        (fun i : Option I => ((U4MapTailTransform.cons k b i : ℕ) : ℚ))))) (m+1)]
  have hcast (k : ℕ) (b : I → ℕ) : point (k : ℚ) (fun i => (b i : ℚ))=
      (fun i : Option I => ((U4MapTailTransform.cons k b i : ℕ) : ℚ)) := by
    funext i
    cases i <;> rfl
  simp only [hcast]
  simp only [U4MapTailTransform.transform_apply,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_comm]
  rfl
theorem be:0=0:=rfl
end
mutual
theorem lift_handle_terms (A : Index) (F : Family (handle A)) (n : A.Tail → ℕ) :
    lift A (fun σ => handleTerms A false (Bool.xor false (σ none))
      (F (handleSector σ false))++handleTerms A true (Bool.xor true (σ none))
        (F (handleSector σ true))) n=
      PowerSeries.X^2*U4MapFPSKernel.H*diagonal (pairLift F n) := by
  change ((Option (Option A.Tail) → Bool) → Terms (Option (Option A.Tail) → ℕ)) at F
  have hp (b : A.Tail → ℕ) :
      dress (rootSeries (sector b none)
        (handleTerms A false (Bool.xor false (sector b none)) (F (handleSector (sector b) false))++
          handleTerms A true (Bool.xor true (sector b none)) (F (handleSector (sector b) true)))
          (fun i => (b i : ℚ)))=
      PowerSeries.X^2*U4MapFPSKernel.H*diagonal (pairSource F b) := by
    have h0 := dressed_bind_triple false (Bool.xor false (sector b none))
      (F (handleSector (sector b) false)) (fun i => (b i : ℚ))
    have h1 := dressed_bind_triple true (Bool.xor true (sector b none))
      (F (handleSector (sector b) true)) (fun i => (b i : ℚ))
    have hx0 : Bool.xor false (Bool.xor false (sector b none))=sector b none := by
      cases sector b none <;> rfl
    have hx1 : Bool.xor true (Bool.xor true (sector b none))=sector b none := by
      cases sector b none <;> rfl
    rw [hx0] at h0
    rw [hx1] at h1
    rw [rootSeries_append,dress_add]
    simp only [handleTerms,U4MapPolynomialIndex.handle,Exponents]
    rw [h0,h1,pairDiagonal_eq,pairDiagonal_eq]
    rw [pairSource,map_add]
    ring
  unfold lift
  dsimp only [handleTerms,U4MapPolynomialIndex.handle,Exponents] at hp ⊢
  have hf := funext hp
  rw [hf]
  have ht := U4MapTailTransform.transform_linear_map n
    ((LinearMap.mulLeft ℚ (PowerSeries.X^2*U4MapFPSKernel.H)).comp diagonal) (pairSource F)
  convert ht.symm using 1 <;> rfl
theorem bf:0=0:=rfl
end
end
end U4MapCandidateRoot
namespace U4MapCandidateRoot
open PowerSeries U4MapRootSeries U4MapDoubleSeries U4MapDoubleDressing
  U4MapPolynomialTerms U4MapActualRootSeries U4MapPolynomialIndex U4MapPolynomialOperators
  U4MapFPSKernel
noncomputable section
set_option maxHeartbeats 600000 in
mutual
theorem pairLift_eq_actual (A : Index) (F : Family (handle A)) (n : A.Tail → ℕ)
    (h : ∀ m,lift (handle A) F (U4MapCanonicalBoundary.consDegree m n)=
      series (A.genus-1) (U4MapCanonicalBoundary.consDegree m n)) :
    pairLift F n=pairSeries (A.genus-1) n := by
  change ((Option (Option A.Tail) → Bool) → Terms (Option (Option A.Tail) → ℕ)) at F
  apply U4MapDoubleSeries.ext
  intro a m
  rw [← coeff_slice,slice_pairLift,coeff2_pairSeries]
  have hm := congrArg (PowerSeries.coeff a) (h m)
  rw [coeff_series] at hm
  refine Eq.trans ?_ (Eq.trans hm ?_)
  · apply congrArg (PowerSeries.coeff a)
    unfold lift
    apply U4MapTailTransform.transform_irrel
  · apply countAt_irrel
theorem bg:0=0:=rfl
end
mutual
theorem actual_handle_lift (A : Index) (F : Family (handle A)) (n : A.Tail → ℕ)
    (hg : 0 < A.genus)
    (h : ∀ m,lift (handle A) F (U4MapCanonicalBoundary.consDegree m n)=
      series (A.genus-1) (U4MapCanonicalBoundary.consDegree m n)) :
    lift A (fun σ => handleTerms A false (Bool.xor false (σ none))
      (F (U4MapPolynomialParity.handleSector σ false))++
      handleTerms A true (Bool.xor true (σ none))
        (F (U4MapPolynomialParity.handleSector σ true))) n=
      PowerSeries.X^2*U4MapFPSKernel.H*handleSeries A.genus n := by
  rw [lift_handle_terms,pairLift_eq_actual A F n h,handleSeries,if_neg (by omega)]
theorem bh:0=0:=rfl
end
end
end U4MapCandidateRoot
namespace U4MapDoubleDressing
open Polynomial PowerSeries U4MapDoubleSeries U4MapDoubleMerge U4MapOddSeries
noncomputable section
mutual
theorem coeff2_smul (q : ℚ) (F : B) (n m : ℕ) : coeff2 n m (q • F)=q*coeff2 n m F := by
  simp only [coeff2,PowerSeries.coeff_smul,smul_eq_mul]
theorem bq:0=0:=rfl
end
def DDLinear : U4MapDoubleSeries.S →ₗ[ℚ] B where
  toFun := DD
  map_add' F G := by
    apply U4MapDoubleSeries.ext
    intro n m
    rw [U4MapDoubleSeries.coeff2_add,coeff2_DD,coeff2_DD,coeff2_DD]
    split_ifs <;> simp
  map_smul' q F := by
    apply U4MapDoubleSeries.ext
    intro n m
    rw [coeff2_smul,coeff2_DD,coeff2_DD]
    split_ifs <;> simp [PowerSeries.coeff_smul]
def inZLinear : U4MapDoubleSeries.S →ₗ[ℚ] B where
  toFun := inZ
  map_add' := map_add inZ
  map_smul' q F := by
    apply U4MapDoubleSeries.ext
    intro n m
    rw [coeff2_smul,coeff2_inZ,coeff2_inZ]
    split_ifs <;> simp [PowerSeries.coeff_smul]
def inWLinear : U4MapDoubleSeries.S →ₗ[ℚ] B where
  toFun := inW
  map_add' := map_add inW
  map_smul' q F := by
    apply U4MapDoubleSeries.ext
    intro n m
    rw [coeff2_smul,coeff2_inW,coeff2_inW]
    split_ifs <;> simp [PowerSeries.coeff_smul]
def rawLinear : U4MapDoubleSeries.S →ₗ[ℚ] U4MapDoubleSeries.S :=
  LinearMap.mulLeft ℚ (PowerSeries.X^2*U4MapOddSeries.J^2)
def signedMergeLinear : U4MapDoubleSeries.S →ₗ[ℚ] B :=
  DDLinear+(LinearMap.mulLeft ℚ diag).comp
    (inZLinear-inWLinear)
def mergeLinear : U4MapDoubleSeries.S →ₗ[ℚ] B :=
  innerEuler.comp (signedMergeLinear.comp rawLinear)
set_option maxHeartbeats 1000000 in
mutual
theorem mergeLinear_apply (F : U4MapDoubleSeries.S) :
    mergeLinear F=innerEuler (signedMerge (raw F)) := by
  unfold mergeLinear
  rw [LinearMap.comp_apply,LinearMap.comp_apply]
  have hm (G : U4MapDoubleSeries.S) : signedMergeLinear G=signedMerge G := rfl
  rw [hm]
  have hr : rawLinear F=raw F := by
    unfold rawLinear raw
    simp only [LinearMap.mulLeft_apply]
    ring
  rw [hr]
theorem br:0=0:=rfl
end
set_option maxHeartbeats 1000000 in
mutual
theorem coeff2_mergeLinear (e : Bool) (P : ℚ[X]) (a k : ℕ) :
    coeff2 a k (mergeLinear (seriesMap e P))=
      if (a+k)%2=(if e then 1 else 0) then
        (k : ℚ)*(a : ℚ)*U4MapOddCentral.mergeEval (U4MapOddCentral.innerMap e P) ((a : ℚ)^2) ((k : ℚ)^2) else 0 := by
  rw [mergeLinear_apply,coeff2_innerEuler]
  by_cases ha : a=0
  · subst a
    rw [coeff2_signedMerge _ (raw_zero _),if_pos (Or.inl rfl)]
    simp
  by_cases hk : k=0
  · subst k
    simp
  by_cases hp : (a+k)%2=(if e then 1 else 0)
  · rw [if_pos hp,coeff_signed_merge e P a k (by omega) (by omega) hp]
    ring
  · rw [if_neg hp,coeff2_signedMerge _ (raw_zero _),if_neg (by omega),
      coeff_raw_seriesMap,if_neg hp]
    by_cases hka : k ≤ a
    · rw [if_pos hka,coeff_raw_seriesMap,if_neg (by omega)]
      ring
    · rw [if_neg hka,coeff_raw_seriesMap,if_neg (by omega)]
      ring
theorem bt:0=0:=rfl
end
end
end U4MapDoubleDressing
namespace U4MapRootSeries
open Polynomial PowerSeries U4MapPolynomialTerms U4MapPolynomialColumns U4MapPolynomialEvaluation
  U4MapOddSeries U4MapDoubleSeries U4MapDoubleDressing U4MapOddCentral U4MapMergePower
noncomputable section
variable {I : Type} [Fintype I]
def mergeEvalTerms (e : Bool) (L : Terms (Option I → ℕ)) (b : I → ℚ) (a k : ℕ) : ℚ :=
  U4MapPolynomialTerms.eval L (fun m => mergeEval (innerMap e (Polynomial.X^m none)) ((a : ℚ)^2) ((k : ℚ)^2)*
    ∏ i,(b i^2)^m (some i))
mutual
theorem coeff_rootSeries_merge (e f : Bool) (L : Terms (Option I → ℕ))
    (b : I → ℚ) (a k : ℕ) :
    PowerSeries.coeff a (rootSeries f (bind L (mergeColumn e)) (point (k : ℚ) b))=
      if a%2=(if f then 1 else 0) then (a : ℚ)*mergeEvalTerms e L b a k else 0 := by
  rw [coeff_rootSeries,eval_bind]
  have he : (fun m => U4MapPolynomialTerms.eval (mergeColumn e m)
      (fun s => U4MapPolynomialEvaluation.monomial s (point (a : ℚ) (point (k : ℚ) b))))=
      (fun m => mergeEval (innerMap e (Polynomial.X^m none)) ((a : ℚ)^2) ((k : ℚ)^2)*
        ∏ i,(b i^2)^m (some i)) := by
    funext m
    rw [mergeColumn_eval]
    rfl
  rw [he] <;> rfl
theorem ar:0=0:=rfl
end
mutual
theorem coeff2_mergeLinear_rootSeries (e : Bool) (L : Terms (Option I → ℕ))
    (b : I → ℚ) (a k : ℕ) :
    coeff2 a k (mergeLinear (rootSeries e L b))=
      if (a+k)%2=(if e then 1 else 0) then (k : ℚ)*(a : ℚ)*mergeEvalTerms e L b a k else 0 := by
  have hc (q : ℚ) (F : U4MapDoubleSeries.S) :
      mergeLinear (PowerSeries.C q*F)=q • mergeLinear F := by
    simpa only [PowerSeries.smul_eq_C_mul] using map_smul mergeLinear q F
  induction L with
  | nil => simp [rootSeries,mergeEvalTerms,U4MapPolynomialTerms.eval,coeff2]
  | cons t L ih =>
    change coeff2 a k (mergeLinear (_+rootSeries e L b))=_
    rw [map_add,U4MapDoubleSeries.coeff2_add,hc]
    simp only [coeff2,PowerSeries.coeff_smul] at ih ⊢
    change (t.1*(∏ i,(b i^2)^t.2 (some i)))*coeff2 a k
      (mergeLinear (seriesMap e (Polynomial.X^t.2 none)))+_= _
    rw [coeff2_mergeLinear,ih]
    by_cases hp : (a+k)%2=(if e then 1 else 0)
    · simp only [if_pos hp,mergeEvalTerms,U4MapPolynomialTerms.eval,List.map_cons,List.sum_cons]
      ring
    · simp [hp]
theorem as:0=0:=rfl
end
mutual
theorem merged_pairRaw (e : Bool) (L : Terms (Option I → ℕ)) (b : I → ℚ) :
    pairRaw false (Bool.xor false e) (bind L (mergeColumn e)) b+
      pairRaw true (Bool.xor true e) (bind L (mergeColumn e)) b=
        mergeLinear (rootSeries e L b) := by
  apply U4MapDoubleSeries.ext
  intro a k
  rw [U4MapDoubleSeries.coeff2_add,coeff2_pairRaw,coeff2_pairRaw,
    coeff_rootSeries_merge,coeff_rootSeries_merge,coeff2_mergeLinear_rootSeries]
  have ha : a%2=0 ∨ a%2=1 := by omega
  have hk : k%2=0 ∨ k%2=1 := by omega
  rcases ha with ha | ha <;> rcases hk with hk | hk <;> cases e <;>
    simp [ha,hk,Nat.add_mod] <;> ring
theorem au:0=0:=rfl
end
end
end U4MapRootSeries
namespace U4MapRootSeries
open Equiv Polynomial PowerSeries U4MapPolynomialTerms U4MapOddSeries
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
mutual
theorem rootSeries_relabel (e : I ≃ J) (f : Bool) (L : Terms (Option J → ℕ)) (b : I → ℚ) :
    rootSeries f (rename (fun m => m ∘ Equiv.optionCongr e) L) b=
      rootSeries f L (fun j => b (e.symm j)) := by
  rw [rootSeries_ringEval,ringEval_rename,rootSeries_ringEval]
  apply congrArg (ringEval L)
  funext m
  change PowerSeries.C (∏ i,(b i^2)^m (some (e i)))*seriesMap f (Polynomial.X^m none)=
      PowerSeries.C (∏ j,(b (e.symm j)^2)^m (some j))*seriesMap f (Polynomial.X^m none)
  have h := e.prod_comp (fun j => (b (e.symm j)^2)^m (some j))
  simp only [e.symm_apply_apply] at h
  rw [h]
theorem av:0=0:=rfl
end
end
end U4MapRootSeries
namespace U4MapCandidateRoot
open Equiv Polynomial PowerSeries U4MapPolynomialTerms U4MapPolynomialIndex U4MapPolynomialParity
  U4MapPolynomialOperators U4MapPolynomialColumns U4MapRootSeries U4MapDoubleSeries
  U4MapDoubleDressing U4MapDressingKernel U4MapTailTransform U4MapFPSKernel
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
mutual
theorem slice_mergedSource (L : Terms (Option I → ℕ)) (b : I → ℕ) (m : ℕ) :
    slice m (dress2 (mergeLinear (rootSeries (sector b none) L (fun i => (b i : ℚ)))))=
      ∑ k ∈ Finset.range (m+1),((k : ℚ)*U4MapKernelHeat.K m k) •
        dress (rootSeries (sector (cons k b) none) (bind L (mergeColumn (sector b none)))
          (point (k : ℚ) (fun i => (b i : ℚ)))) := by
  have h := slice_pairSource (fun _ => bind L (mergeColumn (sector b none))) b m
  rw [pairSource,pairDressed_eq,pairDressed_eq,← dress2_add,merged_pairRaw] at h
  exact h
theorem bi:0=0:=rfl
end
abbrev joinAt_i (i : I) (k : ℕ) (b : {j : I // j ≠ i} → ℕ) : joinAt i k b i=k := by
  simp [joinAt]
mutual
theorem joinAt_other (i : I) (k : ℕ) (b : {j : I // j ≠ i} → ℕ) (j : {j : I // j ≠ i}) :
    joinAt i k b j.val=b j := by simp [joinAt,j.2]
theorem bj:0=0:=rfl
end
mutual
theorem joinAt_option (i : I) (k : ℕ) (b : {j : I // j ≠ i} → ℕ) :
    (fun o => joinAt i k b (Equiv.optionSubtypeNe i o))=cons k b := by
  funext o
  cases o with
  | none => simpa only [Equiv.optionSubtypeNe_none,cons] using joinAt_i i k b
  | some j => simpa only [Equiv.optionSubtypeNe_some,cons] using joinAt_other i k b j
theorem bk:0=0:=rfl
end
mutual
theorem sector_join_root (i : I) (k : ℕ) (b : {j : I // j ≠ i} → ℕ) :
    sector (joinAt i k b) none=sector (cons k b) none := by
  have h := sector_none_reindex (Equiv.optionSubtypeNe i) (joinAt i k b)
  rw [joinAt_option] at h
  exact h.symm
theorem bl:0=0:=rfl
end
mutual
theorem sector_join_merge (i : I) (k : ℕ) (b : {j : I // j ≠ i} → ℕ) :
    mergeSector (sector (joinAt i k b)) i=sector b := by
  rw [sector_merge]
  have h : (fun j : {j : I // j ≠ i} => joinAt i k b j.val)=b := by
    funext j
    exact joinAt_other i k b j
  rw [h]
theorem bm:0=0:=rfl
end
mutual
theorem merge_join_source (A : Index) (i : A.Tail) (F : Family (U4MapPolynomialIndex.merge A i))
    (k : ℕ) (b : {j : A.Tail // j ≠ i} → ℕ) :
    dress (rootSeries (sector (joinAt i k b) none)
      (mergeTerms A i (Bool.xor (sector (joinAt i k b) none) (sector (joinAt i k b) (some i)))
        (F (mergeSector (sector (joinAt i k b)) i))) (fun j => (joinAt i k b j : ℚ)))=
      dress (rootSeries (sector (cons k b) none)
        (bind (F (sector b)) (mergeColumn (sector b none))) (point (k : ℚ) (fun j => (b j : ℚ)))) := by
  have he := congrFun (sector_join_merge i k b) none
  change Bool.xor (sector (joinAt i k b) none) (sector (joinAt i k b) (some i))=sector b none at he
  rw [he,sector_join_merge,sector_join_root,mergeTerms,mergeLabels,rootSeries_relabel]
  congr 2
  funext o
  cases o with
  | none => simp only [Equiv.symm_symm,Equiv.optionSubtypeNe_none,point,joinAt_i]
  | some j => simp only [Equiv.symm_symm,Equiv.optionSubtypeNe_some,point,joinAt_other]
theorem bn:0=0:=rfl
end
end
end U4MapCandidateRoot
namespace U4MapDoubleDressing
open PowerSeries U4MapDoubleSeries U4MapDressingKernel U4MapFPSKernel U4MapAnnulusKernel
noncomputable section
def ordinaryMergeLinear (m : ℕ) : U4MapDoubleSeries.S →ₗ[ℚ] U4MapDoubleSeries.S :=
  (slice m).comp (innerEuler.comp (DDLinear.comp (LinearMap.mulLeft ℚ (PowerSeries.X^2))))
abbrev ordinaryMergeLinear_apply (m : ℕ) (F : U4MapDoubleSeries.S) :
    ordinaryMergeLinear m F=slice m (innerEuler (DD (PowerSeries.X^2*F))) := rfl
def dressedMergeLinear (m : ℕ) : U4MapDoubleSeries.S →ₗ[ℚ] U4MapDoubleSeries.S :=
  (LinearMap.mulLeft ℚ U4MapFPSKernel.H).comp
    (ordinaryMergeLinear m+LinearMap.mulLeft ℚ (2*PowerSeries.X^2*slice m annulus))
mutual
theorem dressedMergeLinear_apply (m : ℕ) (F : U4MapDoubleSeries.S) :
    dressedMergeLinear m F=U4MapFPSKernel.H*(ordinaryMergeLinear m F+
      2*PowerSeries.X^2*F*slice m annulus) := by
  change U4MapFPSKernel.H*(ordinaryMergeLinear m F+(2*PowerSeries.X^2*slice m annulus)*F)=_
  ring
theorem bu:0=0:=rfl
end
mutual
theorem slice_dressedMerge (m : ℕ) (F : U4MapDoubleSeries.S) :
    slice m (dress2 (mergeLinear F))=dressedMergeLinear m (dress F) := by
  rw [mergeLinear_apply,merge_dressing,slice_inZ_mul,map_add]
  have ht : 2*z^2*inZ (dress F)*annulus=inZ (2*PowerSeries.X^2*dress F)*annulus := by
    simp only [map_mul,map_pow,map_ofNat,U4MapDoubleMerge.inZ_X]
  rw [ht,slice_inZ_mul,dressedMergeLinear_apply,ordinaryMergeLinear_apply]
theorem bv:0=0:=rfl
end
end
end U4MapDoubleDressing
namespace U4MapTailTransform
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
variable {R : Type} [AddCommGroup R] [Module ℚ R]
mutual
theorem transform_smul (n : I → ℕ) (q : ℚ) (F : (I → ℕ) → R) :
    transform n (fun b => q • F b)=q • transform n F := by
  change transform n (q • F)=_
  exact map_smul (transform n) q F
theorem ap:0=0:=rfl
end
end
end U4MapTailTransform
namespace U4MapCandidateRoot
open Equiv Polynomial PowerSeries U4MapPolynomialTerms U4MapPolynomialIndex U4MapPolynomialParity
  U4MapPolynomialOperators U4MapRootSeries U4MapDoubleSeries U4MapDoubleDressing U4MapDressingKernel
  U4MapTailTransform U4MapFPSKernel
noncomputable section
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
mutual
theorem lift_merge_terms (A : Index) (i : A.Tail) (F : Family (U4MapPolynomialIndex.merge A i))
    (n : A.Tail → ℕ) :
    lift A (fun σ => mergeTerms A i (Bool.xor (σ none) (σ (some i))) (F (mergeSector σ i))) n=
      dressedMergeLinear (n i) (lift (U4MapPolynomialIndex.merge A i) F
        (fun j => n j.val)) := by
  change ((Option {j : A.Tail // j ≠ i} → Bool) → Terms (Option {j : A.Tail // j ≠ i} → ℕ)) at F
  unfold lift
  dsimp only [U4MapPolynomialIndex.merge]
  rw [transform_without n i]
  have hfin := Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    ((k : ℚ)*U4MapKernelHeat.K (n i) k) •
      transform (fun j : {j : A.Tail // j ≠ i} => n j.val)
        (fun b => dress (rootSeries (sector (joinAt i k b) none)
          (mergeTerms A i (Bool.xor (sector (joinAt i k b) none) (sector (joinAt i k b) (some i)))
            (F (mergeSector (sector (joinAt i k b)) i))) (fun j => (joinAt i k b j : ℚ))))) (n i+1)
  dsimp only [U4MapPolynomialIndex.merge,Exponents,mergeTerms,mergeLabels] at hfin ⊢
  rw [hfin]
  have hp (k : ℕ) (b : {j : A.Tail // j ≠ i} → ℕ) := merge_join_source A i F k b
  dsimp only [mergeTerms,mergeLabels,U4MapPolynomialIndex.merge,Exponents] at hp
  simp only [hp]
  let nr : {j : A.Tail // j ≠ i} → ℕ := fun j => n j.val
  let G : ℕ → ({j : A.Tail // j ≠ i} → ℕ) → PowerSeries ℚ := fun k b =>
    dress (rootSeries (sector (cons k b) none)
      (bind (F (sector b)) (U4MapPolynomialColumns.mergeColumn (sector b none)))
        (point (k : ℚ) (fun j => (b j : ℚ))))
  have hsum : (∑ k ∈ Finset.range (n i+1),((k : ℚ)*U4MapKernelHeat.K (n i) k) • transform nr (G k))=
      transform nr (fun b => ∑ k ∈ Finset.range (n i+1),((k : ℚ)*U4MapKernelHeat.K (n i) k) • G k b) := by
    rw [transform_sum]
    apply Finset.sum_congr rfl
    intro k hk
    exact (transform_smul nr _ (G k)).symm
  change (∑ k ∈ Finset.range (n i+1),((k : ℚ)*U4MapKernelHeat.K (n i) k) • transform nr (G k))=_
  rw [hsum]
  have hpoint (b : {j : A.Tail // j ≠ i} → ℕ) :
      (∑ k ∈ Finset.range (n i+1),((k : ℚ)*U4MapKernelHeat.K (n i) k) • G k b)=
        dressedMergeLinear (n i)
          (dress (rootSeries (sector b none) (F (sector b)) (fun j => (b j : ℚ)))) := by
    rw [← slice_mergedSource,slice_dressedMerge]
  have hf := funext hpoint
  rw [hf]
  have ht := transform_linear_map nr (dressedMergeLinear (n i))
    (fun b => dress (rootSeries (sector b none) (F (sector b)) (fun j => (b j : ℚ))))
  refine ht.symm.trans ?_
  apply congrArg (dressedMergeLinear (n i))
  apply transform_irrel
theorem bo:0=0:=rfl
end
end
end U4MapCandidateRoot
namespace U4MapCandidateRoot
open Equiv Polynomial PowerSeries U4MapPolynomialTerms U4MapPolynomialIndex U4MapPolynomialParity
  U4MapPolynomialOperators U4MapPolynomialFamily U4MapRootSeries U4MapDoubleSeries
  U4MapDoubleDressing U4MapDressingKernel U4MapFPSKernel U4MapActualRootSeries U4MapActualSplit
  U4MapSplitPartition U4MapAnnulusKernel
noncomputable section
mutual
theorem lift_nil (A : Index) (n : A.Tail → ℕ) : lift A (fun _ => []) n=0 := by
  simp [lift,rootSeries_nil,dress_zero,U4MapTailTransform.transform_apply]
theorem bp:0=0:=rfl
end
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
mutual
theorem actual_candidate (A : Index) (hs : 3 ≤ rank A) (n : A.Tail → ℕ) :
    series A.genus n=candidate A n := by
  classical
  have H : ∀ N A,rank A=N → 3 ≤ rank A → ∀ n : A.Tail → ℕ,
      series A.genus n=candidate A n := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro A hN hs n
      by_cases h03 : A.genus=0 ∧ Fintype.card A.Tail=2
      · exact actual_candidate03 A h03.1 h03.2 n
      by_cases h11 : A.genus=1 ∧ Fintype.card A.Tail=0
      · exact actual_candidate11 A h11.1 h11.2 n
      have hlo (B : Index) (hlt : rank B < rank A) (hb : 3 ≤ rank B) (m : B.Tail → ℕ) :
          lift B (family B) m=series B.genus m := by
        exact (ih (rank B) (by omega) B rfl hb m).symm
      have hm (i : A.Tail) :
          lift A (fun σ => mergePart A (fun B _ => family B) σ i) n=
            U4MapFPSKernel.H*(mergeSeries A.genus n i+
              2*PowerSeries.X^2*series A.genus (fun j : {j : A.Tail // j ≠ i} => n j.val)*slice (n i) annulus) := by
        simp only [mergePart]
        rw [lift_merge_terms]
        have hc := merge_stable A hs h03 i
        have hlt : rank (U4MapPolynomialIndex.merge A i) < rank A := by
          have hr := rank_merge A i
          omega
        rw [hlo _ hlt hc,dressedMergeLinear_apply,ordinaryMergeLinear_apply]
        rfl
      have hh : lift A (fun σ => handlePart A (fun B _ => family B) σ) n=
          PowerSeries.X^2*U4MapFPSKernel.H*handleSeries A.genus n := by
        by_cases hg : 0 < A.genus
        · simp only [handlePart,dif_pos hg]
          apply actual_handle_lift A (family (handle A)) n hg
          intro m
          have hb := handle_stable A hs h11 hg
          have hlt : rank (handle A) < rank A := by have hr := rank_handle A hg;omega
          exact hlo _ hlt hb _
        · have hz : A.genus=0 := by omega
          simp [handlePart,hg,lift_nil,handleSeries,hz]
      have hsplit (T : Splits A) :
          lift A (fun σ => splitPart A (fun B _ => family B) σ T) n=
            PowerSeries.X^2*U4MapFPSKernel.H*(if Stable A T then splitTerm A n T else 0) := by
        by_cases hl : 3 ≤ rank (left A T.1 T.2.val)
        · by_cases hr : 3 ≤ rank (right A T.1 (A.genus-T.2.val))
          · simp only [splitPart,dif_pos hl,dif_pos hr,if_pos (show Stable A T from ⟨hl,hr⟩)]
            rw [lift_split]
            have hlt := split_lower A T.1 T.2.val (A.genus-T.2.val) (by omega) hl hr
            rw [hlo _ hlt.1 hl,hlo _ hlt.2 hr]
            unfold splitTerm
            apply congrArg (fun f : PowerSeries ℚ => PowerSeries.X^2*U4MapFPSKernel.H*f)
            apply congrArg₂ (·*·)
            · apply series_irrel
            · apply series_irrel
          · simp only [splitPart,dif_pos hl,dif_neg hr,lift_nil,Stable,
              show ¬(3 ≤ rank (left A T.1 T.2.val) ∧ 3 ≤ rank (right A T.1 (A.genus-T.2.val))) by tauto,
              ite_false,mul_zero]
        · simp only [splitPart,dif_neg hl,lift_nil,Stable,
            show ¬(3 ≤ rank (left A T.1 T.2.val) ∧ 3 ≤ rank (right A T.1 (A.genus-T.2.val))) by tauto,
            ite_false,mul_zero]
      rw [actual_reduced_equation A n hs h03,candidate_stable_rec A n hs h03 h11]
      unfold U4MapPolynomialFamily.composite
      rw [lift_append,lift_append,lift_collect,lift_collect]
      simp only [hm,hh,hsplit]
      simp only [← Finset.mul_sum,stableSum]
      have ha : (∑ i : A.Tail,2*PowerSeries.X^2*series A.genus
          (fun j : {j : A.Tail // j ≠ i} => n j.val)*slice (n i) annulus)=
          2*PowerSeries.X^2*(∑ i : A.Tail,slice (n i) annulus*
            series A.genus (fun j : {j : A.Tail // j ≠ i} => n j.val)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      rw [Finset.sum_add_distrib,ha]
      ring
  exact H (rank A) A rfl hs n
theorem bq:0=0:=rfl
end
end
end U4MapCandidateRoot
namespace U4MapEvenKernel
open Equiv PowerSeries U4MapKernelHeat U4MapBinomial U4MapTailTransform
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
def doubleChoice (v : ℕ) (a : I → Fin (v+1)) : Choices (fun _ : I => 2*v) :=
  fun i => ⟨2*(a i).val,by
    change 2*(a i).val < 2*v+1
    have h : (a i).val < v+1 := (a i).isLt
    omega⟩
def halfChoice (v : ℕ) (k : Choices (fun _ : I => 2*v)) : I → Fin (v+1) :=
  fun i => ⟨(k i).val/2,by
    change (k i).val/2 < v+1
    have h : (k i).val < 2*v+1 := (k i).isLt
    omega⟩
mutual
theorem half_double (v : ℕ) (a : I → Fin (v+1)) : halfChoice v (doubleChoice v a)=a := by
  funext i
  apply Fin.ext
  dsimp only [halfChoice,doubleChoice]
  omega
theorem aa:0=0:=rfl
end
mutual
theorem double_half (v : ℕ) (k : Choices (fun _ : I => 2*v))
    (he : ∀ i,(k i).val%2=0) : doubleChoice v (halfChoice v k)=k := by
  funext i
  apply Fin.ext
  have hi := he i
  dsimp only [doubleChoice,halfChoice]
  omega
theorem ab:0=0:=rfl
end
mutual
theorem K_double (v a : ℕ) (ha : a ≤ v) : K (2*v) (2*a)=bin v a := by
  have hm : (2*v-2*a)%2=0 := by omega
  have hd : (2*v-2*a)/2=v-a := by omega
  rw [K,if_pos ⟨by omega,hm⟩,bin,binNat,if_pos ha,hd]
theorem ac:0=0:=rfl
end
mutual
theorem weight_double (v : ℕ) (a : I → Fin (v+1)) :
    weight (fun _ : I => 2*v) (doubleChoice v a)=∏ i,U4MapMultiAlgebra.weight v (a i) := by
  unfold weight
  apply Finset.prod_congr rfl
  intro i hi
  change ((2*(a i).val : ℕ) : ℚ)*K (2*v) (2*(a i).val)=_
  rw [K_double v (a i).val (by have h := (a i).isLt;omega)]
  simp only [U4MapMultiAlgebra.weight,Nat.cast_mul,Nat.cast_ofNat]
theorem ad:0=0:=rfl
end
mutual
theorem weight_even (v : ℕ) (k : Choices (fun _ : I => 2*v))
    (hk : weight (fun _ : I => 2*v) k ≠ 0) : ∀ i,(k i).val%2=0 := by
  intro i
  have hi := (k i).isLt
  by_contra hm
  have hK : K (2*v) (k i).val=0 := by
    rw [K,if_neg (by omega)]
  apply hk
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact mul_eq_zero_of_right _ hK
theorem ae:0=0:=rfl
end
mutual
theorem transform_even {R : Type} [AddCommGroup R] [Module ℚ R]
    (v : ℕ) (G : (I → ℕ) → R) :
    transform (fun _ : I => 2*v) G=
      ∑ a : I → Fin (v+1),(∏ i,U4MapMultiAlgebra.weight v (a i)) • G (fun i => 2*(a i).val) := by
  classical
  rw [transform_apply]
  have he (k : Choices (fun _ : I => 2*v))
      (hne : weight (fun _ : I => 2*v) k • G (values k) ≠ 0) : ∀ i,(k i).val%2=0 := by
    apply weight_even v k
    intro hw
    exact hne (by rw [hw,zero_smul])
  apply Finset.sum_bij_ne_zero (fun k _ _ => halfChoice v k)
  · intro k hk hne
    exact Finset.mem_univ _
  · intro k hk hne l hl hlne hkl
    calc
      k=doubleChoice v (halfChoice v k) := (double_half v k (he k hne)).symm
      _=doubleChoice v (halfChoice v l) := congrArg (doubleChoice v) hkl
      _=l := double_half v l (he l hlne)
  · intro a ha hne
    refine ⟨doubleChoice v a,Finset.mem_univ _,?_,half_double v a⟩
    rw [weight_double]
    exact hne
  · intro k hk hne
    have h := congrArg (fun l : Choices (fun _ : I => 2*v) =>
      weight (fun _ : I => 2*v) l • G (values l)) (double_half v k (he k hne))
    rw [weight_double] at h
    exact h.symm
theorem af:0=0:=rfl
end
end
end U4MapEvenKernel
namespace U4MapCandidateRoot
open Equiv Polynomial PowerSeries U4MapPolynomialTerms U4MapPolynomialIndex U4MapPolynomialParity
  U4MapPolynomialOperators U4MapPolynomialEvaluation U4MapRootSeries U4MapDressingKernel
  U4MapTailTransform U4MapEvenKernel
noncomputable section
def rawValue (A : Index) (F : Family A) (bs : Option A.Tail → ℕ) : ℚ :=
  if bs none%2=(if sector (fun i => bs (some i)) none then 1 else 0) then
    eval (F (sector (fun i => bs (some i))))
      (fun m => monomial m (fun i => (bs i : ℚ))) else 0
mutual
theorem coeff_lift_all (A : Index) (F : Family A) (n : A.Tail → ℕ) (n0 : ℕ) :
    PowerSeries.coeff n0 (lift A F n)=transform (U4MapTailTransform.cons n0 n) (rawValue A F) := by
  rw [lift,transform_linear_map,transform_option]
  rw [Fin.sum_univ_eq_sum_range (fun a => ((a : ℚ)*U4MapKernelHeat.K n0 a) •
    transform n (fun b => rawValue A F (U4MapTailTransform.cons a b))) (n0+1)]
  simp only [coeff_dress,coeff_rootSeries,transform_apply,Finset.smul_sum,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro k hk
  have hp : point (a : ℚ) (fun i => (values k i : ℚ))=
      (fun i : Option A.Tail => ((U4MapTailTransform.cons a (values k) i : ℕ) : ℚ)) := by
    funext i
    cases i <;> rfl
  rw [hp]
  have hv : rawValue A F (U4MapTailTransform.cons a (values k))=
      if a%2=(if sector (values k) none then 1 else 0) then
        eval (F (sector (values k))) (fun m => monomial m
          (fun i => ((U4MapTailTransform.cons a (values k) i : ℕ) : ℚ))) else 0 := by
    rfl
  rw [hv]
  by_cases he : a%2=(if sector (values k) none then 1 else 0)
  · simp only [if_pos he]
    ring
  · simp only [if_neg he]
    ring
theorem br:0=0:=rfl
end
mutual
theorem sector_twice {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ) :
    sector (fun i => 2*b i)=(fun _ => false) := by
  funext i
  cases i with
  | none => simp [sector,parityBit,flag]
  | some i => simp [sector,parityBit]
theorem bt:0=0:=rfl
end
mutual
theorem coeff_lift_uniform (A : Index) (F : Family A) (v : ℕ) :
    PowerSeries.coeff (2*v) (lift A F (fun _ => 2*v))=
      ∑ a : Option A.Tail → Fin (v+1),(∏ i,U4MapMultiAlgebra.weight v (a i))*
        eval (F (fun _ => false)) (fun m => monomial m (fun i => 2*(a i).val)) := by
  rw [coeff_lift_all]
  have hn : U4MapTailTransform.cons (2*v) (fun _ : A.Tail => 2*v)=
      (fun _ : Option A.Tail => 2*v) := by funext i;cases i <;> rfl
  rw [hn,transform_even]
  apply Finset.sum_congr rfl
  intro a ha
  change (∏ i,U4MapMultiAlgebra.weight v (a i))*rawValue A F (fun i => 2*(a i).val)=_
  unfold rawValue
  rw [sector_twice,if_pos (by simp)]
  simp only [Nat.cast_mul,Nat.cast_ofNat]
theorem bu:0=0:=rfl
end
end
end U4MapCandidateRoot
namespace U4MapCandidateRoot
open Equiv Polynomial PowerSeries U4MapPolynomialTerms U4MapPolynomialColumns U4MapPolynomialIndex
  U4MapPolynomialParity U4MapPolynomialOperators U4MapPolynomialFamily U4MapPolynomialEvaluation
  U4MapRootSeries U4MapCandidateDiagonal U4MapTermsDiagonal U4MapDoubleSeries U4MapActualRootSeries
noncomputable section
variable {I : Type} [Fintype I]
mutual
theorem monomial_twice (m : I → ℕ) (x : I → ℚ) :
    U4MapPolynomialEvaluation.monomial m (fun i => 2*x i)=4^U4MapPolynomialColumns.degree m*U4MapPolynomialEvaluation.monomial m x := by
  have hp (i : I) : ((2*x i)^2)^m i=(4 : ℚ)^m i*(x i^2)^m i := by
    rw [mul_pow,mul_pow]
    norm_num
  simp only [U4MapPolynomialEvaluation.monomial,hp,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,U4MapPolynomialColumns.degree]
theorem bv:0=0:=rfl
end
mutual
theorem inputEval_relabel (j : ℕ) (e : Fin j ≃ I) (L : Terms (I → ℕ)) (x : Fin j → ℚ) :
    U4MapTermsDiagonal.inputEval (U4MapCandidateDiagonal.dilate (U4MapPolynomialTerms.rename (fun m => m ∘ e) L)) x=
      U4MapPolynomialTerms.eval L (fun m => U4MapPolynomialEvaluation.monomial m (fun i => 2*x (e.symm i))) := by
  simp only [U4MapTermsDiagonal.inputEval,U4MapPolynomialTerms.eval,U4MapCandidateDiagonal.dilate,U4MapPolynomialTerms.rename,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  change (t.1*4^U4MapPolynomialColumns.degree (t.2 ∘ e))*(∏ i, (x i^2)^t.2 (e i))=
      t.1*U4MapPolynomialEvaluation.monomial t.2 (fun i => 2*x (e.symm i))
  rw [monomial_twice]
  have hd : U4MapPolynomialColumns.degree (t.2 ∘ e)=U4MapPolynomialColumns.degree t.2 := e.sum_comp t.2
  have hp := e.prod_comp (fun i => (x (e.symm i)^2)^t.2 i)
  simp only [e.symm_apply_apply] at hp
  rw [hd]
  change _=t.1*(4^U4MapPolynomialColumns.degree t.2*(∏ i, (x (e.symm i)^2)^t.2 i))
  rw [← hp]
  ring
theorem bw:0=0:=rfl
end
set_option maxHeartbeats 800000 in
mutual
theorem uniform_candidate_model (g n v : ℕ) :
    PowerSeries.coeff (2*v) (candidate (atIndex g n) (fun _ => 2*v))=modelCount g n v := by
  letI : DecidableEq (Fin n) := Classical.decEq _
  rw [candidate,coeff_lift_uniform]
  symm
  unfold modelCount
  let e : (Fin (n+1) → Fin (v+1)) ≃ (Option (Fin n) → Fin (v+1)) :=
    { toFun := fun k i => k ((labels n).symm i)
      invFun := fun a i => a (labels n i)
      left_inv := by intro k;funext i;simp
      right_inv := by intro a;funext i;simp }
  apply Fintype.sum_equiv e
  intro k
  have hp : (∏ i : Fin (n+1),U4MapMultiAlgebra.weight v (k i))=
      ∏ i : Option (Fin n),U4MapMultiAlgebra.weight v ((e k) i) := by
    have h := (labels n).prod_comp (fun i => U4MapMultiAlgebra.weight v ((e k) i))
    simpa only [e,Equiv.coe_fn_mk,Equiv.symm_apply_apply] using h
  rw [hp]
  have he := inputEval_relabel (n+1) (labels n)
    (family (atIndex g n) (fun _ => false)) (fun i => ((k i).val : ℚ))
  convert congrArg ((∏ i : Option (Fin n),U4MapMultiAlgebra.weight v ((e k) i))*·) he using 1 <;> rfl
theorem bx:0=0:=rfl
end
mutual
theorem literal_model (g n v : ℕ) (hs : 3 ≤ 3*g+n+1) (hv : 0<v) :
    (U4MapLiteralDictionary.literalCount g v (n+1) : ℚ)=modelCount g n v := by
  have h := congrArg (PowerSeries.coeff (2*v))
    (actual_candidate (atIndex g n) (by simpa only [atIndex_rank] using hs) (fun _ => 2*v))
  rw [coeff_series,uniform_candidate_model] at h
  have hl := U4MapCanonicalBoundary.actualPS_uniform g v n hv
  change countAt g (2*v) (fun _ : Fin n => 2*v)=(U4MapLiteralDictionary.literalCount g v (n+1) : ℚ) at hl
  have hc : countAt g (2*v) (fun _ : Fin n => 2*v)=
      @countAt (Fin n) (instFintypeTail (atIndex g n)) (instDecidableEqTail (atIndex g n))
        g (2*v) (fun _ => 2*v) := by
    apply countAt_irrel
  have h' : @countAt (Fin n) (instFintypeTail (atIndex g n)) (instDecidableEqTail (atIndex g n))
      g (2*v) (fun _ => 2*v)=modelCount g n v := by
    convert h using 1 <;> rfl
  exact hl.symm.trans (hc.trans h')
theorem bz:0=0:=rfl
end
end
end U4MapCandidateRoot
namespace U4MapAnnulusKernel
open Equiv PowerSeries U4MapDoubleSeries U4MapDoubleDressing U4MapKernelHeat
  U4MapBinomial U4MapEvenKernel
noncomputable section
mutual
theorem annulus_uniform_sum (n : ℕ) :
    coeff2 n n annulus=∑ k ∈ Finset.range (n+1),(k : ℚ)*(K n k)^2 := by
  rw [annulus_as_dressed,coeff_dress2]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [coeff2_innerEuler,coeff2_diag]
  rw [Finset.sum_eq_single p]
  · by_cases hp0 : p=0 <;> simp [hp0] <;> ring
  · intro q hq hqp
    rw [if_neg (by tauto)]
    ring
  · intro hbad
    exact False.elim (hbad hp)
theorem ak:0=0:=rfl
end
abbrev K_odd_uniform (v a : ℕ) : K (2*v) (2*a+1)=0 := by
  rw [K,if_neg (by omega)]
mutual
theorem sum_even_range {R : Type} [AddCommMonoid R] (v : ℕ) (F : ℕ → R)
    (ho : ∀ a,F (2*a+1)=0) :
    (∑ k ∈ Finset.range (2*v+1),F k)=∑ a ∈ Finset.range (v+1),F (2*a) := by
  rw [Finset.sum_range_succ,U4MapMergePower.sum_range_even_odd,Finset.sum_range_succ]
  simp only [ho,add_zero]
theorem al:0=0:=rfl
end
mutual
theorem annulus_uniform_binomial (v : ℕ) :
    coeff2 (2*v) (2*v) annulus=∑ a ∈ Finset.range (v+1),2*(a : ℚ)*(bin v a)^2 := by
  rw [annulus_uniform_sum,sum_even_range v (fun k => (k : ℚ)*(K (2*v) k)^2)
    (by intro a;rw [K_odd_uniform];ring)]
  apply Finset.sum_congr rfl
  intro a ha
  rw [K_double v a (by have h := Finset.mem_range.mp ha;omega)]
  push_cast
  ring
theorem am:0=0:=rfl
end
def telescope (v a : ℕ) : ℚ := ((v : ℚ)-a)^2*(bin v a)^2
mutual
theorem telescope_step (v a : ℕ) :
    telescope v a-telescope v (a+1)=4*(v : ℚ)*(a+1)*(bin v (a+1))^2 := by
  have h := congrArg (fun q : ℚ => q^2) (bin_step v a)
  dsimp only [telescope]
  push_cast
  linear_combination -h
theorem an:0=0:=rfl
end
mutual
theorem weighted_square_binomial (v : ℕ) (hv : 0<v) :
    (∑ a ∈ Finset.range (v+1),2*(a : ℚ)*(bin v a)^2)=
      (v : ℚ)/2*(Nat.centralBinom v : ℚ)^2 := by
  have ht (n : ℕ) : (∑ a ∈ Finset.range n,(telescope v a-telescope v (a+1)))=
      telescope v 0-telescope v n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih];ring
  have hs : (∑ a ∈ Finset.range (v+1),(a : ℚ)*(bin v a)^2)=
      ∑ a ∈ Finset.range v,((a+1 : ℕ) : ℚ)*(bin v (a+1))^2 := by
    rw [Finset.sum_range_succ']
    simp
  have he : 4*(v : ℚ)*(∑ a ∈ Finset.range (v+1),(a : ℚ)*(bin v a)^2)=
      (v : ℚ)^2*(Nat.centralBinom v : ℚ)^2 := by
    rw [hs,Finset.mul_sum]
    have hf : (∑ a ∈ Finset.range v,4*(v : ℚ)*(((a+1 : ℕ) : ℚ)*(bin v (a+1))^2))=
        ∑ a ∈ Finset.range v,(telescope v a-telescope v (a+1)) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [telescope_step]
      push_cast
      ring
    rw [hf,ht]
    simp [telescope,bin_zero,Nat.centralBinom]
  have hvQ : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hv)
  apply mul_left_cancel₀ (show (4 : ℚ)*v ≠ 0 by exact mul_ne_zero (by norm_num) hvQ)
  have htw : (∑ a ∈ Finset.range (v+1),2*(a : ℚ)*(bin v a)^2)=
      2*(∑ a ∈ Finset.range (v+1),(a : ℚ)*(bin v a)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  rw [htw]
  linear_combination 2*he
theorem ao:0=0:=rfl
end
mutual
theorem annulus_uniform (v : ℕ) (hv : 0<v) :
    coeff2 (2*v) (2*v) annulus=(v : ℚ)/2*(Nat.centralBinom v : ℚ)^2 := by
  rw [annulus_uniform_binomial,weighted_square_binomial v hv]
theorem ap:0=0:=rfl
end
end
end U4MapAnnulusKernel
namespace U4MapCanonicalBoundary
open PowerSeries U4MapActualRootSeries U4MapDoubleDressing U4MapAnnulusKernel
noncomputable section
mutual
theorem literal_annulus_count (v : ℕ) (hv : 0<v) :
    (U4MapLiteralDictionary.literalCount 0 v 2 : ℚ)=
      (v : ℚ)/2*(Nat.centralBinom v : ℚ)^2 := by
  have h := actualPS_uniform 0 v 1 hv
  change countAt 0 (2*v) (fun _ : Fin 1 => 2*v)=_ at h
  have hs := congrArg (PowerSeries.coeff (2*v)) (series_planar_annulus (2*v))
  rw [coeff_series,coeff_slice,annulus_uniform v hv] at hs
  rw [← h]
  exact hs
theorem co:0=0:=rfl
end
end
end U4MapCanonicalBoundary
namespace U4MapFinal
open Polynomial U4MapLiteralDictionary U4MapCanonicalBoundary U4MapCandidateDiagonal
  U4MapCandidateRoot
noncomputable section
def annulusPoly : ℚ[X] := Polynomial.C (1/2 : ℚ)*Polynomial.X*(Polynomial.X+1)^2
mutual
theorem annulusPoly_degree : annulusPoly.natDegree=3 := by
  have hc : (Polynomial.C (1/2 : ℚ) : ℚ[X]) ≠ 0 := by norm_num
  have hx : (Polynomial.X+1 : ℚ[X]) ≠ 0 := by
    simpa only [Polynomial.C_1] using Polynomial.X_add_C_ne_zero (1 : ℚ)
  rw [annulusPoly,Polynomial.natDegree_mul (mul_ne_zero hc Polynomial.X_ne_zero) (pow_ne_zero 2 hx),
    Polynomial.natDegree_mul hc Polynomial.X_ne_zero,Polynomial.natDegree_C,Polynomial.natDegree_X,
    Polynomial.natDegree_pow]
  have hd : (Polynomial.X+1 : ℚ[X]).natDegree=1 := by
    simpa only [Polynomial.C_1] using Polynomial.natDegree_X_add_C (1 : ℚ)
  rw [hd] <;> norm_num
theorem aa:0=0:=rfl
end
mutual
theorem literal_polynomial : ∀ g j : ℕ,0<j → ∃ P : ℚ[X],P.natDegree=3*(g+j-1) ∧
    ∀ v : ℕ,0<v → (literalCount g v j : ℚ)=(catalan v : ℚ)^j*P.eval (v : ℚ) := by
  intro g j hj
  cases j with
  | zero => omega
  | succ n =>
    by_cases hs : 3 ≤ 3*g+n+1
    · refine ⟨polynomial g n,?_,?_⟩
      · simpa only [Nat.succ_eq_add_one] using polynomial_degree g n hs
      · intro v hv
        rw [literal_model g n v hs hv,modelCount_factor]
    · have hg : g=0 := by omega
      have hn : n ≤ 1 := by omega
      subst g
      interval_cases n
      · refine ⟨1,by simp,?_⟩
        intro v hv
        simpa using literal_disc_count v hv
      · refine ⟨annulusPoly,by simpa using annulusPoly_degree,?_⟩
        intro v hv
        rw [literal_annulus_count v hv]
        have hc := congrArg (fun n : ℕ => (n : ℚ)) (succ_mul_catalan_eq_centralBinom v)
        push_cast at hc
        rw [← hc]
        simp only [annulusPoly,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
          Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_one]
        ring
theorem ab:0=0:=rfl
end
end
end U4MapFinal
theorem OMA.solution : type_of% @OMA.S_arxiv_2505_01633.main := by
  exact U4MapFinal.literal_polynomial
