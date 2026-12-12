import OMAReductions.R_IrvingLeather_irving_leather_growth_rate_R2
import Mathlib

-- Step IrvingLeather.irving_leather_growth_rate.R2.H2: hypothesis H2 of reduction IrvingLeather.irving_leather_growth_rate.R2 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open StableMarriage IrvingLeather Filter
open scoped Topology


namespace OMA.AuxStep

variable {A : Type}

-- Equal leading bits occupy the first half of the ranks. Women reverse the order.
def dbl (n : ℕ) (r : A → A → ℕ) (x y : Bool × A) :=
  (if x.1 = y.1 then 0 else n) + r x.2 y.2

structure Valid (n : ℕ) (r : A → A → ℕ) : Prop where
  bound : ∀ x y, r x y < n
  row : ∀ x, Function.Injective (r x)
  sym : ∀ x y, r x y = r y x

theorem doubleValid {n : ℕ} {r : A → A → ℕ} (h : Valid n r) :
    Valid (2*n) (dbl n r) := by
  constructor
  · intro x y
    have := h.bound x.2 y.2
    unfold dbl
    split <;> omega
  · rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩ he
    have := h.bound x y
    have := h.bound x z
    simp only [dbl] at he
    have hy : y = z := h.row x (by split_ifs at he <;> omega)
    subst z
    cases i <;> cases j <;> cases k <;> simp_all
  · intro x y
    unfold dbl
    simp only [h.sym x.2 y.2, eq_comm (a := x.1)]

def Good (r : A → A → ℕ) (u : Equiv.Perm A) :=
  ∀ x z, r x (u z) < r x (u x) → r z (u z) < r x (u z) → False

def join (f : Equiv.Perm (Bool × A)) (p : Equiv.Perm A × Equiv.Perm A) :=
  (Equiv.prodCongrRight (fun i : Bool => if i then p.2 else p.1)).trans f

theorem joinInj (f : Equiv.Perm (Bool × A)) : Function.Injective (join f) := by
  intro p q he
  apply Prod.ext
  · exact Equiv.ext fun x => congrArg Prod.snd (f.injective
      (DFunLike.congr_fun he (false,x)))
  · exact Equiv.ext fun x => congrArg Prod.snd (f.injective
      (DFunLike.congr_fun he (true,x)))

def flipB (b : Bool) : Equiv.Perm (Bool × A) where
  toFun x := (xor b x.1,x.2)
  invFun x := (xor b x.1,x.2)
  left_inv := by rintro ⟨i,x⟩; cases b <;> cases i <;> rfl
  right_inv := by rintro ⟨i,x⟩; cases b <;> cases i <;> rfl

theorem sideGood {n : ℕ} {r : A → A → ℕ} (h : Valid n r)
    (b : Bool) (p : Equiv.Perm A × Equiv.Perm A)
    (hp : Good r p.1) (hq : Good r p.2) :
    Good (dbl n r) (join (flipB b) p) := by
  rintro ⟨i,x⟩ ⟨j,z⟩
  have aux (a c : Equiv.Perm A) := And.intro (h.bound x (a x))
    (And.intro (h.bound z (c z)) (h.bound x (c z)))
  have := aux p.1 p.2
  have := aux p.2 p.1
  specialize hp x z
  specialize hq x z
  intro ha hb
  cases b <;> cases i <;> cases j <;>
    simp [dbl, join, flipB] at ha hb <;> first | exact hp ha hb | exact hq ha hb | omega

-- For the middle interval, group by parity of the first two bits.
-- Complementing the parity on the women’s side shifts the old ranks by n.
def twist (b : Bool) : Equiv.Perm (Bool × Bool × A) where
  toFun x := (x.2.1, xor b (xor x.1 x.2.1), x.2.2)
  invFun x := (xor (xor b x.2.1) x.1, x.1, x.2.2)
  left_inv := by rintro ⟨i,j,x⟩; cases b <;> cases i <;> cases j <;> rfl
  right_inv := by rintro ⟨i,j,x⟩; cases b <;> cases i <;> cases j <;> rfl

def mid (p : Equiv.Perm (Bool × A) × Equiv.Perm (Bool × A)) :=
  (twist false).symm.trans (join (twist true) p)

theorem midInj : Function.Injective (mid (A := A)) := by
  intro p q he
  apply joinInj (twist true)
  apply Equiv.ext
  intro x
  simpa only [mid, Equiv.trans_apply, Equiv.symm_apply_apply] using
    DFunLike.congr_fun he (twist false x)

variable {n : ℕ} {r : A → A → ℕ}

theorem inside (n : ℕ) (r : A → A → ℕ) (i : Bool) (x y : Bool × A) :
    dbl (2*n) (dbl n r) (twist false (i,x)) (twist true (i,y)) = n + dbl n r x y := by
  obtain ⟨j,x⟩ := x
  obtain ⟨k,y⟩ := y
  cases i <;> cases j <;> cases k <;> simp [dbl, twist] <;> omega

theorem outside (h : Valid n r) (i j : Bool) (hne : i ≠ j) (x y : Bool × A) :
    dbl (2*n) (dbl n r) (twist false (i,x)) (twist true (j,y)) < n ∨
    3*n ≤ dbl (2*n) (dbl n r) (twist false (i,x)) (twist true (j,y)) := by
  obtain ⟨a,x⟩ := x
  obtain ⟨b,y⟩ := y
  have := h.bound x y
  cases i <;> cases j <;> cases a <;> cases b <;> simp_all [dbl, twist] <;> omega

theorem midGood (h : Valid n r) (p : Equiv.Perm (Bool × A) × Equiv.Perm (Bool × A))
    (hp : Good (dbl n r) p.1) (hq : Good (dbl n r) p.2) :
    Good (dbl (2*n) (dbl n r)) (mid p) := by
  let u := fun i : Bool => if i then p.2 else p.1
  have act (i : Bool) (x : Bool × A) :
      mid p (twist false (i,x)) = twist true (i,u i x) := by
    simp [mid, join, u]
  intro a b
  obtain ⟨⟨i,x⟩,rfl⟩ := (twist false).surjective a
  obtain ⟨⟨j,y⟩,rfl⟩ := (twist false).surjective b
  rw [act, act, inside, inside]
  by_cases hij : i = j
  · subst j
    rw [inside, Nat.add_lt_add_iff_left, Nat.add_lt_add_iff_left]
    cases i
    · exact hp x y
    · exact hq x y
  · have := outside h i j hij x (u j y)
    have := (doubleValid h).bound x (u i x)
    omega

open scoped Classical

def Side (b : Bool) (u : Equiv.Perm (Bool × A)) :=
  ∀ x, (u x).1 = xor b x.1

theorem uniqueSide [Nonempty A] {u : Equiv.Perm (Bool × A)} {b c : Bool}
    (hb : Side b u) (hc : Side c u) : b = c := by
  obtain ⟨x⟩ := ‹Nonempty A›
  simpa using (hb (false,x)).symm.trans (hc (false,x))

theorem midSide (b : Bool) (p : Equiv.Perm (Bool × A) × Equiv.Perm (Bool × A)) :
    Side b (mid p) ↔ Side b p.1 ∧ Side b p.2 := by
  constructor
  · intro h
    constructor
    · intro x
      simpa [mid, join, twist] using h (twist false (false,x))
    · intro x
      simpa [mid, join, twist] using h (twist false (true,x))
  · rintro ⟨h,g⟩ y
    obtain ⟨⟨i,x⟩,rfl⟩ := (twist false).surjective y
    simp only [mid, Equiv.trans_apply, Equiv.symm_apply_apply]
    cases i
    · exact h x
    · exact g x

def Family (r : A → A → ℕ) (s : Finset (Equiv.Perm A)) := ∀ u ∈ s, Good r u

theorem assemble [Nonempty A] (h : Valid n r) (s : Finset (Equiv.Perm A))
    (hs : Family r s) (t : Finset (Equiv.Perm (Bool × A)))
    (ht : Family (dbl n r) t) (ht' : ∀ u ∈ t, ∀ b, ¬ Side b u) :
    ∃ w, Family (dbl n r) w ∧ w.card = 2*s.card^2 + t.card ∧
      ∀ b, (w.filter (Side b)).card = s.card^2 := by
  let f := fun b => (s ×ˢ s).image (join (flipB b))
  have card (b) : (f b).card = s.card^2 := by
    unfold f
    rw [Finset.card_image_of_injective _ (joinInj _),
      Finset.card_product, sq]
  have side (b) (u) (hu : u ∈ f b) : Side b u := by
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hu
    exact fun _ => rfl
  have good (b) : Family (dbl n r) (f b) := by
    intro u hu
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    exact sideGood h b p (hs _ ha) (hs _ hb)
  have d : Disjoint (f false) (f true) := by
    apply Finset.disjoint_left.mpr
    intro u ha hb
    exact Bool.false_ne_true (uniqueSide (side _ u ha) (side _ u hb))
  have e : Disjoint (f false ∪ f true) t := by
    apply Finset.disjoint_left.mpr
    intro u ha hb
    rcases Finset.mem_union.mp ha with hu | hu <;> exact ht' u hb _ (side _ u hu)
  refine ⟨f false ∪ f true ∪ t, ?_, ?_, ?_⟩
  · intro u hu
    simp only [Finset.mem_union] at hu
    rcases hu with (ha|ha)|ha
    · exact good false u ha
    · exact good true u ha
    · exact ht u ha
  · rw [Finset.card_union_of_disjoint e, Finset.card_union_of_disjoint d, card, card, two_mul]
  · intro b
    rw [← card b]
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨(ha|ha)|ha,hb⟩
      · rwa [uniqueSide hb (side false u ha)]
      · rwa [uniqueSide hb (side true u ha)]
      · exact (ht' u ha b hb).elim
    · intro hu
      exact ⟨by cases b <;> tauto, side b u hu⟩

-- Remove the two uniform cases from the middle family. Each costs a⁴ pairs.
theorem middle [Nonempty A] (h : Valid n r) (s : Finset (Equiv.Perm (Bool × A)))
    (hs : Family (dbl n r) s) (a : ℕ) (hc : ∀ b, (s.filter (Side b)).card = a^2) :
    ∃ t, Family (dbl (2*n) (dbl n r)) t ∧ (∀ u ∈ t, ∀ b, ¬ Side b u) ∧
      t.card + 2*a^4 = s.card^2 := by
  let m := (s ×ˢ s).image mid
  let f := fun b => m.filter (Side b)
  have card (b) : (f b).card = a^4 := by
    unfold f m
    rw [Finset.filter_image, Finset.card_image_of_injective _ midInj]
    have eq : (s ×ˢ s).filter (fun x => Side b (mid x)) =
        s.filter (Side b) ×ˢ s.filter (Side b) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, midSide]
      tauto
    rw [eq, Finset.card_product, hc]
    ring
  have d : Disjoint (f false) (f true) := by
    apply Finset.disjoint_left.mpr
    intro u ha hb
    exact Bool.false_ne_true (uniqueSide (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
  have sub : f false ∪ f true ⊆ m :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  refine ⟨m \ (f false ∪ f true), ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hu).1
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    exact midGood h p (hs _ ha) (hs _ hb)
  · intro u hu b hb
    obtain ⟨hm,hno⟩ := Finset.mem_sdiff.mp hu
    apply hno
    have mem : u ∈ f b := Finset.mem_filter.mpr ⟨hm,hb⟩
    cases b
    · exact Finset.mem_union_left _ mem
    · exact Finset.mem_union_right _ mem
  · have eq := Finset.card_sdiff_add_card_eq_card sub
    rw [Finset.card_union_of_disjoint d, card, card, ← two_mul] at eq
    rw [eq]
    unfold m
    rw [Finset.card_image_of_injective _ midInj, Finset.card_product, sq]

theorem build (k : ℕ) :
    ∃ (B : Type) (_ : Fintype B), Nonempty B ∧ Fintype.card B = 2^k ∧
    ∃ (r : B → B → ℕ), Valid (2^k) r ∧
    ∃ s, Family (dbl (2^k) r) s ∧ s.card = irvingLeatherCount (k+1) ∧
      ∀ b, (s.filter (Side b)).card = irvingLeatherCount k ^ 2 := by
  induction k with
  | zero =>
    let r : Unit → Unit → ℕ := fun _ _ => 0
    have h : Valid (2^0) r := ⟨by simp [r], fun _ _ _ _ => Subsingleton.elim _ _, fun _ _ => rfl⟩
    let s : Finset (Equiv.Perm Unit) := {Equiv.refl _}
    have hs : Family r s := fun _ _ _ _ ha => (lt_irrefl _ ha).elim
    obtain ⟨w,hw,hc,hf⟩ := assemble h s hs ∅ (by simp [Family]) (by simp)
    exact ⟨Unit, inferInstance, inferInstance, by simp, r,h,w,hw,
      by simpa [s,irvingLeatherCount] using hc, by simpa [s,irvingLeatherCount] using hf⟩
  | succ k ih =>
    obtain ⟨B,inst,inh,hB,r,h,s,hs,hc,hf⟩ := ih
    obtain ⟨t,ht,ht',he⟩ := middle h s hs _ hf
    obtain ⟨w,hw,hwc,hwf⟩ := assemble (doubleValid h) s hs t ht ht'
    refine ⟨Bool × B, inferInstance, inferInstance, by simp [hB,pow_succ'],
      dbl (2^k) r, by rw [pow_succ']; exact doubleValid h, w, ?_, ?_, ?_⟩
    · rw [pow_succ']
      exact hw
    · rw [hwc, irvingLeatherCount, ← hc]
      omega
    · rw [← hc]
      exact hwf

open OMA.R_IrvingLeather_irving_leather_growth_rate_R2

theorem realize [Fintype A] (hA : Fintype.card A = n) (h : Valid n r)
    (s : Finset (Equiv.Perm A)) (hs : Family r s) : s.card ≤ maxStableMatchings n := by
  let e := Fintype.equivFinOfCardEq hA
  choose rank hr using fun x => sorted_rank (r x ∘ e.symm) ((h.row x).comp e.symm.injective)
  let q : Profile n := ⟨fun i => rank (e.symm i),
    fun i => (rank (e.symm i)).trans Fin.revPerm⟩
  have stable (u : s) : IsStable q (e.permCongr u.val) := by
    intro m w hb
    obtain ⟨x,rfl⟩ := e.surjective m
    obtain ⟨z,rfl⟩ := (u.val.trans e).surjective w
    have hinv : (e.permCongr u.val).symm (e (u.val z)) = e z :=
      (e.permCongr u.val).symm_apply_eq.mpr (by simp [Equiv.permCongr_apply])
    have ha := hb.2.1
    have hc := hb.2.2
    simp only [q, Equiv.trans_apply, hinv, Equiv.symm_apply_apply, Fin.revPerm_apply,
      Fin.rev_lt_rev, hr, Function.comp_apply] at hc
    simp only [q, Equiv.trans_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      hr, Function.comp_apply] at ha
    apply hs _ u.property x z ha
    rw [h.sym z (u.val z), h.sym x (u.val z)]
    exact hc
  have le : Fintype.card s ≤ numStableMatchings q := by
    unfold numStableMatchings
    exact Fintype.card_le_of_injective (fun u => ⟨_,stable u⟩)
      (fun _ _ he => Subtype.ext (e.permCongr.injective (congrArg Subtype.val he)))
  rw [Fintype.card_coe] at le
  exact le.trans (Finset.le_sup (f := fun p => numStableMatchings p) (Finset.mem_univ q))

end OMA.AuxStep

open OMA.AuxStep

theorem OMA.solution : OMA.R_IrvingLeather_irving_leather_growth_rate_R2.H2 := by
  intro k
  cases k with
  | zero =>
    let r : Unit → Unit → ℕ := fun _ _ => 0
    have h : Valid (2^0) r := ⟨by simp [r], fun _ _ _ _ => Subsingleton.elim _ _, fun _ _ => rfl⟩
    have hs : Family r {Equiv.refl Unit} := fun _ _ _ _ ha => (lt_irrefl _ ha).elim
    simpa [irvingLeatherCount] using realize (by simp) h _ hs
  | succ k =>
    obtain ⟨B,inst,_,hB,r,h,s,hs,hc,_⟩ := build k
    rw [← hc, pow_succ']
    exact realize (by simp [hB]) (doubleValid h) s hs
