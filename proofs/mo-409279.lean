import OMAStatements.S_mo_409279
import Mathlib

open OMA.S_mo_409279

namespace OMA.P_mo_409279

open Function

abbrev Members (G : FinGroup) (A : Subgrp G) := {x : G.Carrier // A.mem x = true}

instance (G : FinGroup) : Finite G.Carrier := Finite.of_equiv _ G.toFin.symm

lemma count_sum {m : Nat} (P : Fin m → Bool) (k : Nat) (hk : k ≤ m) :
    countFinPred P k hk = ∑ i : Fin k, if P (Fin.castLE hk i) = true then 1 else 0 := by
  induction k with
  | zero => simp [countFinPred]
  | succ k ih =>
    rw [countFinPred, Fin.sum_univ_castSucc, ih]
    rfl

lemma card_members (G : FinGroup) (A : Subgrp G) :
    Nat.card (Members G A) = subgrpCard G A := by
  classical
  unfold subgrpCard
  rw [count_sum]
  let P := fun i : Fin G.card => A.mem (G.toFin.symm i) = true
  have h := Nat.card_congr (G.toFin.subtypeEquiv (p := fun x => A.mem x = true) (q := P) (by intro x; simp [P]))
  rw [h, Nat.subtype_card (Finset.univ.filter P) (by simp)]
  simpa [P] using (Finset.sum_boole (R := Nat) P Finset.univ).symm

lemma card_congr_mem (G : FinGroup) (A B : Subgrp G) (h : ∀ x, A.mem x = B.mem x) :
    subgrpCard G A = subgrpCard G B := by
  simp [subgrpCard, funext h]

variable {p : Nat} (T : CycloDiamondTower p)

lemma prod_bij (hs : SplitsInL T) (hr : TotallyRamInKInf T) (n : Nat) : Bijective (fun z : Members (T.G n) (T.H n) × Members (T.G n) (T.N n) =>
    (T.G n).mul z.1.val z.2.val) := by
  apply Surjective.bijective_of_nat_card_le
  · intro g
    obtain ⟨a,b,ha,hb,rfl⟩ := hr n g
    exact ⟨(⟨a,hs n a (T.I_le_D n a ha)⟩,⟨b,hb⟩), rfl⟩
  · rw [Nat.card_prod, card_members, card_members, T.H_card, T.N_card,
      Nat.card_eq_of_equiv_fin (T.G n).toFin, T.G_card, pow_succ]

lemma mem_eq (hs : SplitsInL T) (hr : TotallyRamInKInf T) (n : Nat) (x : (T.G n).Carrier) :
    (T.I n).mem x = (T.H n).mem x ∧ (T.D n).mem x = (T.H n).mem x := by
  have hi : (T.I n).mem x = true → (T.D n).mem x = true := T.I_le_D n x
  have hd := hs n x
  have hh : (T.H n).mem x = true → (T.I n).mem x = true := by
    intro hx
    obtain ⟨a,b,ha,hb,hab⟩ := hr n x
    have e := (prod_bij T hs hr n).injective (a₁ := (⟨x,hx⟩,⟨_,(T.N n).one_mem⟩))
      (a₂ := (⟨a,hs n a (T.I_le_D n a ha)⟩,⟨b,hb⟩)) (by simp only [(T.G n).mul_one]; exact hab)
    have ex : x = a := congrArg (fun z => z.1.val) e
    rwa [ex]
  cases ei : (T.I n).mem x <;> cases ed : (T.D n).mem x <;> cases eh : (T.H n).mem x <;> simp_all

lemma inter_one (hs : SplitsInL T) (hr : TotallyRamInKInf T) (n : Nat) (x : (T.G n).Carrier)
    (hx : (T.H n).mem x = true) (hn : (T.N n).mem x = true) : x = (T.G n).one := by
  have e := (prod_bij T hs hr n).injective (a₁ := (⟨x,hx⟩,⟨_,(T.N n).one_mem⟩))
    (a₂ := (⟨_,(T.H n).one_mem⟩,⟨x,hn⟩)) (by simp [(T.G n).mul_one, (T.G n).one_mul])
  exact congrArg (fun z => z.1.val) e

lemma inter_card (hs : SplitsInL T) (hr : TotallyRamInKInf T) (n : Nat) (A : Subgrp (T.G n)) (ha : ∀ x, A.mem x = true → (T.H n).mem x = true) :
    subgrpCard (T.G n) (interSubgrp (T.G n) A (T.N n)) = 1 := by
  rw [← card_members, Nat.card_eq_one_iff_exists]
  refine ⟨⟨_,(interSubgrp _ A (T.N n)).one_mem⟩, fun y => Subtype.ext ?_⟩
  have h := Bool.and_eq_true_iff.mp y.property
  exact inter_one T hs hr n y.val (ha _ h.1) h.2

lemma split_bij (hs : SplitsInL T) (hr : TotallyRamInKInf T) (n : Nat) : Bijective (canonicalSplitMap (T.G n) (T.N n) (T.D n)) := by
  constructor
  · intro a b hab
    have h : (T.D n).mem ((T.G n).mul ((T.G n).inv a.val) b.val) = true := Quotient.exact hab
    have e := inter_one T hs hr n _ (hs n _ h) ((T.N n).mul_mem _ _ ((T.N n).inv_mem _ a.property) b.property)
    apply Subtype.ext
    have ee := congrArg ((T.G n).mul a.val) e
    rwa [← (T.G n).mul_assoc, (T.G n).mul_right_inv, (T.G n).one_mul, (T.G n).mul_one, eq_comm] at ee
  · intro q
    induction q using Quotient.inductionOn with
    | h g =>
      obtain ⟨a,b,ha,hb,rfl⟩ := hr n g
      refine ⟨⟨b,hb⟩, Quotient.sound ?_⟩
      change (T.D n).mem ((T.G n).mul ((T.G n).inv b) ((T.G n).mul a b)) = true
      rw [← (T.G n).mul_assoc]
      have hh := T.H_normal n ((T.G n).inv b) a (hs n a (T.I_le_D n a ha))
      have he : (T.G n).inv ((T.G n).inv b) = b := by
        have e := congrArg (fun z => (T.G n).mul z b) ((T.G n).mul_left_inv ((T.G n).inv b))
        rwa [(T.G n).mul_assoc, (T.G n).mul_left_inv, (T.G n).mul_one, (T.G n).one_mul] at e
      rw [he] at hh
      rwa [(mem_eq T hs hr n _).2]

lemma step_bij (hs : SplitsInL T) (hr : TotallyRamInKInf T) (n : Nat) : Bijective (inducedCosetMap (T.proj n) (T.proj_maps_D n)) := by
  let f : Members (T.G (n+1)) (T.N (n+1)) → Members (T.G n) (T.N n) :=
    fun x => ⟨(T.proj n).toFun x, T.proj_maps_N n _ x.property⟩
  have hf : Bijective f := Injective.bijective_of_nat_card_le
    (fun a b h => Subtype.ext (T.proj_N_inj n _ _ a.property b.property (congrArg Subtype.val h)))
    (by rw [card_members, card_members, T.N_card, T.N_card])
  let e := Equiv.ofBijective _ (split_bij T hs hr (n+1))
  let e' := Equiv.ofBijective _ (split_bij T hs hr n)
  have h : inducedCosetMap (T.proj n) (T.proj_maps_D n) = e' ∘ f ∘ e.symm := by
    funext q
    obtain ⟨x,rfl⟩ := e.surjective q
    simp only [comp_apply, Equiv.symm_apply_apply]
    rfl
  rw [h]
  exact e'.bijective.comp (hf.comp e.symm.bijective)

lemma eval_bij (hs : SplitsInL T) (hr : TotallyRamInKInf T) : Bijective (evalAtZero T) := by
  let e := fun n => Equiv.ofBijective _ (step_bij T hs hr n)
  constructor
  · intro a b hab
    have h : ∀ n, a.seq n = b.seq n := by
      intro n
      induction n with
      | zero => exact hab
      | succ n ih => exact (e n).injective ((a.compat n).trans (ih.trans (b.compat n).symm))
    cases a; cases b; congr; exact funext h
  · intro q
    let s : (n : Nat) → CosetSpace (T.G n) (T.D n) := Nat.rec q (fun n v => (e n).symm v)
    exact ⟨⟨s, fun n => (e n).apply_symm_apply (s n)⟩, rfl⟩

def grp (p n : Nat) [NeZero p] [NeZero (p^n)] : FinGroup where
  Carrier := ZMod p × ZMod (p^n)
  card := p^(n+1)
  toFin := ((Equiv.prodCongr (ZMod.finEquiv p).toEquiv.symm (ZMod.finEquiv (p^n)).toEquiv.symm).trans finProdFinEquiv).trans (finCongr (by rw [pow_succ, mul_comm]))
  one := 0
  mul := (· + ·)
  inv := Neg.neg
  mul_assoc := add_assoc
  one_mul := zero_add
  mul_one := add_zero
  mul_left_inv := neg_add_cancel
  mul_right_inv := add_neg_cancel

def side (p n : Nat) [NeZero p] [NeZero (p^n)] (b : Bool) : Subgrp (grp p n) where
  mem x := if b then decide (x.1 = 0) else decide (x.2 = 0)
  one_mem := by cases b <;> simp [grp]
  mul_mem := by cases b <;> simp_all [grp] <;> intros <;> simp_all
  inv_mem := by cases b <;> simp_all [grp]
  
def full (p n : Nat) [NeZero p] [NeZero (p^n)] : Subgrp (grp p n) where
  mem _ := true
  one_mem := rfl
  mul_mem := by simp
  inv_mem := by simp

lemma side_card (p n : Nat) [NeZero p] [NeZero (p^n)] (b : Bool) :
    subgrpCard (grp p n) (side p n b) = if b then p^n else p := by
  rw [← card_members]
  cases b
  · change Nat.card {x : ZMod p × ZMod (p^n) // decide (x.2 = 0) = true} = p
    let e : {x : ZMod p × ZMod (p^n) // decide (x.2 = 0) = true} ≃ ZMod p :=
      ⟨fun x => x.val.1, fun a => ⟨(a,0),by simp⟩,
        fun x => Subtype.ext (Prod.ext rfl (of_decide_eq_true x.property).symm), fun _ => rfl⟩
    exact (Nat.card_congr e).trans (Nat.card_zmod p)
  · change Nat.card {x : ZMod p × ZMod (p^n) // decide (x.1 = 0) = true} = p^n
    let e : {x : ZMod p × ZMod (p^n) // decide (x.1 = 0) = true} ≃ ZMod (p^n) :=
      ⟨fun x => x.val.2, fun a => ⟨(0,a),by simp⟩,
        fun x => Subtype.ext (Prod.ext (of_decide_eq_true x.property).symm rfl), fun _ => rfl⟩
    exact (Nat.card_congr e).trans (Nat.card_zmod _)

def tower (p : Nat) (hp : 2 ≤ p) (b : Bool) : CycloDiamondTower p := by
  haveI : NeZero p := ⟨by omega⟩
  let f := fun n => ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p^n))
  refine {
    p_ge_two := hp
    G := fun n => grp p n
    G_card := fun _ => rfl
    H := fun n => side p n true
    N := fun n => side p n false
    H_normal := ?_
    N_normal := ?_
    H_card := fun n => side_card p n true
    N_card := fun n => side_card p n false
    D := fun n => if b then side p n true else full p n
    I := fun n => if b then side p n true else full p n
    I_le_D := fun _ _ h => h
    proj := fun n => ⟨fun x => (x.1,f n x.2), by
      intro a c
      exact Prod.ext rfl (map_add _ _ _)⟩
    proj_surj := ?_
    proj_maps_H := ?_
    proj_maps_N := ?_
    proj_N_inj := ?_
    proj_maps_D := ?_
    proj_D_surj := ?_
  }
  · intro n g h hh
    change decide (h.1 = 0) = true at hh
    change decide (g.1 + h.1 + -g.1 = 0) = true
    simpa [add_assoc, add_comm, add_left_comm] using hh
  · intro n g h hh
    change decide (h.2 = 0) = true at hh
    change decide (g.2 + h.2 + -g.2 = 0) = true
    simpa [add_assoc, add_comm, add_left_comm] using hh
  · intro n y
    obtain ⟨z,hz⟩ := ZMod.castHom_surjective (pow_dvd_pow p (Nat.le_succ n)) y.2
    exact ⟨(y.1,z),Prod.ext rfl hz⟩
  · intro n x hx; simpa [side] using hx
  · intro n x hx; simp [side] at hx; simp [side, hx]
  · intro n x y hx hy h
    have h1 := congrArg Prod.fst h
    simp [side] at hx hy
    exact Prod.ext h1 (hx.trans hy.symm)
  · cases b <;> simp [side, full]
  · intro n y hy
    obtain ⟨z,hz⟩ := ZMod.castHom_surjective (pow_dvd_pow p (Nat.le_succ n)) y.2
    exact ⟨(y.1,z),by cases b <;> simpa [side, full] using hy, Prod.ext rfl hz⟩

lemma tower_ram (p : Nat) (hp : 2 ≤ p) (b : Bool) : TotallyRamInKInf (tower p hp b) := by
  intro n g
  exact ⟨(0,g.2),(g.1,0), by cases b <;> simp [tower, side, full],
    by simp [tower, side], by apply Prod.ext <;> simp [tower, grp]⟩

end OMA.P_mo_409279

open OMA.P_mo_409279

theorem OMA.solution : type_of% @OMA.S_mo_409279.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p T hs hr n
    refine ⟨fun x => (mem_eq T hs hr n x).1, fun x => (mem_eq T hs hr n x).2, ?_,
      inter_card T hs hr n _ (fun x h => hs n x (T.I_le_D n x h))⟩
    rw [card_congr_mem _ _ (T.H n) (by intro x; simp [interSubgrp, (mem_eq T hs hr n x).1]), T.H_card]
  · intro p T hs hr
    exact ⟨fun n => ⟨Equiv.ofBijective _ (split_bij T hs hr n),fun _ => rfl⟩,
      ⟨Equiv.ofBijective _ (eval_bij T hs hr),fun _ => rfl⟩⟩
  · intro p T hs hr
    refine ⟨fun n => ⟨inter_card T hs hr n _ (hs n), fun x hx => ?_⟩, ?_, ?_⟩
    · exact inter_one T hs hr n x (hs n x (Bool.and_eq_true_iff.mp hx).1) (Bool.and_eq_true_iff.mp hx).2
    · intro k a
      refine ⟨k, ?_⟩
      rw [brauerTrivial, card_congr_mem _ _ (T.H k) (fun x => (mem_eq T hs hr k x).2), T.H_card]
      exact dvd_mul_left _ _
    · intro h; have hh := Nat.le_of_dvd (by decide : 0 < 1) (show p ∣ 1 by simpa [brauerTrivial] using h); have := T.p_ge_two; omega
  · intro p hp
    haveI : NeZero p := ⟨by omega⟩
    refine ⟨⟨tower p hp true, fun n x h => h, tower_ram p hp true⟩,
      ⟨tower p hp false, tower_ram p hp false, ?_, ?_, ?_⟩⟩
    · intro h
      have e := h 0 (1,0) rfl
      have hp1 : (1 : ZMod p) ≠ 0 := by
        haveI : Fact (1 < p) := ⟨by omega⟩
        exact one_ne_zero
      exact hp1 (by simpa [tower, side] using e)
    · intro n
      rw [card_congr_mem _ _ ((tower p hp false).N n) (by intro x; simp [interSubgrp, tower, full]), (tower p hp false).N_card]
    · intro n c d
      induction c using Quotient.inductionOn with
      | h x =>
        induction d using Quotient.inductionOn with
        | h y => exact Quotient.sound (by rfl)
