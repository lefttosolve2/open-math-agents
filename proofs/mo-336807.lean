import OMAStatements.S_mo_336807
import Mathlib

-- Problem: mo-336807
-- Upstream: https://mathoverflow.net/questions/336807
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_336807
open OMA.S_mo_336807
variable {n : ℕ}

def e (p : Perm n) : Equiv.Perm (Fin n) :=
  ⟨p.toFun, p.invFun, p.left_inv, p.right_inv⟩

def pack (p : Equiv.Perm (Fin n)) : Perm n :=
  ⟨p, p.symm, p.left_inv, p.right_inv⟩

lemma extP {p q : Perm n} (h : p.toFun = q.toFun) : p = q :=
  congrArg pack (show e p = e q from Equiv.ext (congrFun h))

def weight (b : Bool) : ℤˣ := if b then -1 else 1

lemma wx (f : ℕ → Bool) (m : ℕ) :
    weight (xorNat f m) = ∏ i : Fin m, weight (f i) := by
  induction m with
  | zero => simp [xorNat, weight]
  | succ m ih =>
    rw [xorNat, Fin.prod_univ_castSucc]
    change _ = (∏ i : Fin m, weight (f i)) * weight (f m)
    rw [← ih]
    cases xorNat f m <;> cases f m <;> simp [weight]

open Equiv.Perm in
lemma parity (p : Perm n) : permSign p = false ↔ signAux (e p) = 1 := by
  have hw : weight (permSign p) = signAux (e p) := by
    unfold permSign
    simp_rw [wx]
    rw [Finset.prod_comm]
    unfold signAux
    have hf : finPairsLT n = Finset.univ.sigma fun j : Fin n =>
        Finset.univ.filter fun i : Fin n => i < j := by
      ext a
      simp [mem_finPairsLT]
    rw [hf, Finset.prod_sigma]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : i < j
    · have hne := (e p).injective.ne (ne_of_gt h)
      simp only [le_iff_lt_or_eq, or_iff_left hne]
      simp [weight, h, j.isLt, e]
      split <;> simp_all only [if_pos, if_false]
    · simp [weight, h, show ¬ i.val < j.val from h]
  rw [← hw]
  cases permSign p <;> simp [weight]

lemma sums (f : Fin n → ℤ) : sumFin f = ∑ i, f i := by
  have aux (m : ℕ) (h : m ≤ n) :
      sumFinAux f m h = ∑ i : Fin m, f (i.castLE h) := by
    induction m with
    | zero => simp [sumFinAux]
    | succ m ih =>
      rw [sumFinAux, Fin.sum_univ_castSucc, ih]
      rfl
  exact aux n le_rfl

lemma criterion (I J : CoreFreeInclusion n) :
    HasUnitalPlanarEmbedding I J ↔
      ∃ b : Perm n, ∀ g : J.Carrier, ∃ a : I.Carrier, conjPerm b (J.act g) = I.act a := by
  classical
  constructor
  · rintro ⟨b, hb, _⟩
    let P (t : Fin n → Fin n) := ∃ a, t = (I.act a).toFun
    let f : BoxTensor n n := fun t => if P t then 1 else 0
    have hf : IsInvariantBox I f := by
      intro g t
      have hh : P (fun i => (I.act g).toFun (t i)) ↔ P t := by
        constructor
        · rintro ⟨a, ha⟩
          refine ⟨I.mul (I.inv g) a, ?_⟩
          rw [I.act_mul, I.act_inv]
          funext i
          change t i = (I.act g).invFun ((I.act a).toFun i)
          rw [← ha]
          exact ((I.act g).left_inv _).symm
        · rintro ⟨a, rfl⟩
          exact ⟨I.mul g a, by rw [I.act_mul]; rfl⟩
      simp only [f, hh]
    refine ⟨b, fun g => ?_⟩
    have h := hb n f hf g b.toFun
    change f (conjPerm b (J.act g)).toFun = f (fun i => b.invFun (b.toFun i)) at h
    have hi : P id := ⟨I.one, by rw [I.act_one]; rfl⟩
    rw [show (fun i => b.invFun (b.toFun i)) = id from funext b.left_inv] at h
    simp [f, hi] at h
    obtain ⟨a, ha⟩ := h
    exact ⟨a, extP ha⟩
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_, ?_, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, ?_⟩
    · intro k f hf g t
      obtain ⟨a, ha⟩ := hb g
      have h := hf a (fun i => b.invFun (t i))
      rw [← ha] at h
      simpa only [conjPerm, mulPerm, invPerm, b.right_inv, transportBox] using h
    · intro k f g h
      funext t
      simpa only [transportBox, b.left_inv] using congrFun h (fun i => b.toFun (t i))
    · intro k i j
      funext t
      have hin : Function.Injective b.invFun := Function.LeftInverse.injective b.right_inv
      simp [transportBox, deltaBox, hin.eq_iff]
    · intro f g
      funext t
      simp only [transportBox, contractBox2, sums]
      refine Fintype.sum_equiv (e b) _ _ fun z => ?_
      simp only [apply_ite b.invFun, e, Equiv.coe_fn_mk, b.left_inv]

open Equiv.Perm

def alt (n : ℕ) : CoreFreeInclusion n where
  Carrier := AltPerm n
  one := ⟨idPerm n, (parity _).mpr (signAux_one n)⟩
  mul a b := ⟨mulPerm a.val b.val, (parity _).mpr (by
    change signAux (e a.val * e b.val) = 1
    rw [signAux_mul, (parity _).mp a.property, (parity _).mp b.property, one_mul])⟩
  inv a := ⟨invPerm a.val, (parity _).mpr ((signAux_inv (e a.val)).trans
    ((parity _).mp a.property))⟩
  act := Subtype.val
  act_one := rfl
  act_mul _ _ := rfl
  act_inv _ := rfl
  faithful _ _ := Subtype.ext

lemma altTrans (hn : 3 ≤ n) : IsTransitive (alt n) := by
  intro x y
  by_cases h : x = y
  · exact ⟨(alt n).one, h⟩
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({x,y} : Finset (Fin n))) (t := Finset.univ) (by simp [h]; omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  let p := Equiv.swap x z * Equiv.swap x y
  have hp : permSign (pack p) = false := by
    apply (parity _).mpr
    change signAux (Equiv.swap x z * Equiv.swap x y) = 1
    rw [signAux_mul, signAux_swap (Ne.symm hz.1), signAux_swap h]
    simp
  refine ⟨(⟨pack p, hp⟩ : AltPerm n), ?_⟩
  change p x = y
  simp [p, Equiv.swap_apply_of_ne_of_ne (Ne.symm h) (Ne.symm hz.2)]

lemma altCrit (I : CoreFreeInclusion n) :
    HasUnitalPlanarEmbedding (alt n) I ↔ ∀ g, permSign (I.act g) = false := by
  rw [criterion]
  constructor
  · rintro ⟨b, hb⟩ g
    obtain ⟨a, ha⟩ := hb g
    have hh : permSign (conjPerm b (I.act g)) = false := by
      rw [ha]
      exact (show AltPerm n from a).property
    rw [parity] at hh ⊢
    change signAux ((e b)⁻¹ * (e (I.act g) * e b)) = 1 at hh
    rw [signAux_mul, signAux_mul, mul_left_comm, ← signAux_mul, inv_mul_cancel,
      signAux_one, mul_one] at hh
    exact hh
  · intro h
    exact ⟨idPerm n, fun g => ⟨(⟨I.act g, h g⟩ : AltPerm n), rfl⟩⟩

end OMA.Aux_mo_336807

open OMA.Aux_mo_336807 OMA.S_mo_336807 in
theorem OMA.solution : type_of% @OMA.S_mo_336807.main := by
  intro n
  refine ⟨criterion, ?_, ?_, alt n, ⟨rfl, fun _ => rfl⟩, altTrans, altCrit, ?_⟩
  · intro x y
    exact ⟨pack (Equiv.swap x y), Equiv.swap_apply_left x y⟩
  · intro I
    rw [criterion, criterion]
    refine ⟨⟨idPerm n, fun g => ⟨I.act g, rfl⟩⟩, ?_, ?_⟩
    · rintro ⟨b, hb⟩ p
      obtain ⟨a, ha⟩ := hb (conjPerm (invPerm b) p)
      refine ⟨a, ha.symm.trans (extP ?_)⟩
      change (conjPerm b (conjPerm (invPerm b) p)).toFun = p.toFun
      funext i
      simp [conjPerm, mulPerm, invPerm, b.left_inv]
    · intro h
      refine ⟨idPerm n, fun p => ?_⟩
      obtain ⟨a, ha⟩ := h p
      exact ⟨a, ha.symm⟩
  · intro hn he
    let x : Fin n := ⟨0, by omega⟩
    let y : Fin n := ⟨1, by omega⟩
    have h := (parity _).mp ((altCrit _).mp he (pack (Equiv.swap x y)))
    change Equiv.Perm.signAux (Equiv.swap x y) = 1 at h
    rw [Equiv.Perm.signAux_swap (show x ≠ y by simp [x, y])] at h
    exact absurd h (by decide)
