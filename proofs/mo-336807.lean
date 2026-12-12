import OMAStatements.S_mo_336807
import Mathlib.GroupTheory.Perm.Fin

-- Crux
-- ∀ (n : Nat) (p q : Perm n),
--   permSign (mulPerm p q) = xor (permSign p) (permSign q).

open scoped BigOperators
open Finset
open OMA.S_mo_336807

namespace OMA.S_mo_336807

private def toEquiv {n : Nat} (p : Perm n) : Equiv.Perm (Fin n) :=
  ⟨p.toFun, p.invFun, p.left_inv, p.right_inv⟩

private def ofEquiv {n : Nat} (p : Equiv.Perm (Fin n)) : Perm n :=
  ⟨p, p.symm, p.left_inv, p.right_inv⟩

private def signUnit (b : Bool) : ℤˣ :=
  if b then -1 else 1

private theorem signUnit_xor (a b : Bool) :
    signUnit (xor a b) = signUnit a * signUnit b := by
  cases a <;> cases b <;> apply Units.ext <;> rfl

private theorem signUnit_injective : Function.Injective signUnit := by
  intro a b h
  cases a <;> cases b <;> try rfl
  all_goals
    have h' := congrArg (fun u : ℤˣ => (u : ℤ)) h
    norm_num [signUnit] at h'

private theorem xorNat_units (f : Nat → Bool) (m : Nat) :
    signUnit (xorNat f m) = ∏ i : Fin m, signUnit (f i.val) := by
  induction m with
  | zero => simp [xorNat, signUnit]
  | succ m ih =>
    rw [xorNat, signUnit_xor, ih, Fin.prod_univ_castSucc]
    rfl

private theorem permSign_units {n : Nat} (p : Perm n) :
    signUnit (permSign p) = Equiv.Perm.sign (toEquiv p) := by
  unfold permSign
  simp_rw [xorNat_units]
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hs : Finset.Ioi i = Finset.univ.filter (fun j => i < j) := by
    ext j
    simp
  rw [hs, Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · have hreverse : ¬ p.toFun i = p.toFun j :=
      fun h => (ne_of_lt hij) ((toEquiv p).injective h)
    by_cases hp : p.toFun j < p.toFun i
    · have hnot : ¬ p.toFun i < p.toFun j := not_lt_of_ge hp.le
      simp [hij, Fin.lt_def.mp hij, j.isLt, signUnit, Fin.lt_def.mp hp, toEquiv, hnot]
    · have hlt : p.toFun i < p.toFun j := lt_of_le_of_ne (le_of_not_gt hp) hreverse
      simp [Fin.lt_def.mp hij, j.isLt, signUnit, Fin.lt_def.not.mp hp, toEquiv, hlt]
  · simp [hij, Fin.lt_def.not.mp hij, signUnit]

private theorem permSign_mul {n : Nat} (p q : Perm n) :
    permSign (mulPerm p q) = xor (permSign p) (permSign q) := by
  apply signUnit_injective
  rw [signUnit_xor, permSign_units, permSign_units, permSign_units]
  exact Equiv.Perm.sign_mul (toEquiv p) (toEquiv q)

private theorem perm_ext {n : Nat} {p q : Perm n} (h : p.toFun = q.toFun) : p = q := by
  have hi : p.invFun = q.invFun := by
    funext x
    apply (toEquiv q).injective
    change q.toFun (p.invFun x) = q.toFun (q.invFun x)
    rw [← h, p.right_inv]
    rw [h, q.right_inv]
  cases p
  cases q
  cases h
  cases hi
  rfl

private theorem sumFinAux_sum {n : Nat} (f : Fin n → Int) (m : Nat) (hm : m ≤ n) :
    sumFinAux f m hm = ∑ i : Fin m, f (i.castLE hm) := by
  induction m with
  | zero => simp [sumFinAux]
  | succ m ih =>
    rw [sumFinAux, Fin.sum_univ_castSucc, ih]
    rfl

private theorem sumFin_sum {n : Nat} (f : Fin n → Int) :
    sumFin f = ∑ i : Fin n, f i :=
  sumFinAux_sum f n (Nat.le_refl n)

private theorem transport_contract {n : Nat} (β : Perm n) (f g : BoxTensor n 2) :
    transportBox β (contractBox2 f g) =
      contractBox2 (transportBox β f) (transportBox β g) := by
  funext t
  simp only [transportBox, contractBox2, sumFin_sum]
  refine Finset.sum_equiv (toEquiv β) (fun _ => by simp) (fun z _ => ?_)
  simp [toEquiv, apply_ite, β.left_inv]

-- The indicator of the orbit of the identity tuple detects exactly the action image.
private noncomputable def orbitBox {n : Nat} (I : CoreFreeInclusion n) : BoxTensor n n := by
  classical
  exact fun t => if ∃ g : I.Carrier, t = (I.act g).toFun then 1 else 0

private theorem orbitBox_invariant {n : Nat} (I : CoreFreeInclusion n) :
    IsInvariantBox I (orbitBox I) := by
  classical
  intro g t
  have horbit :
      (∃ h : I.Carrier, (fun i => (I.act g).toFun (t i)) = (I.act h).toFun) ↔
        ∃ h : I.Carrier, t = (I.act h).toFun := by
    constructor
    · rintro ⟨h, hh⟩
      refine ⟨I.mul (I.inv g) h, ?_⟩
      rw [I.act_mul, I.act_inv]
      funext i
      have e := congrFun hh i
      change t i = (I.act g).invFun ((I.act h).toFun i)
      rw [← e, (I.act g).left_inv]
    · rintro ⟨h, rfl⟩
      refine ⟨I.mul g h, ?_⟩
      rw [I.act_mul]
      rfl
  simp only [orbitBox, horbit]

private theorem embedding_iff {n : Nat} (I₁ I₂ : CoreFreeInclusion n) :
    HasUnitalPlanarEmbedding I₁ I₂ ↔
      ∃ β : Perm n, ∀ g₂ : I₂.Carrier, ∃ g₁ : I₁.Carrier,
        conjPerm β (I₂.act g₂) = I₁.act g₁ := by
  classical
  constructor
  · rintro ⟨β, hinvariant, _⟩
    refine ⟨β, fun g₂ => ?_⟩
    have h := hinvariant n (orbitBox I₁) (orbitBox_invariant I₁) g₂ β.toFun
    change orbitBox I₁ (conjPerm β (I₂.act g₂)).toFun =
      orbitBox I₁ (fun r => β.invFun (β.toFun r)) at h
    simp only [β.left_inv] at h
    have hone : ∃ g : I₁.Carrier, (fun r => r) = (I₁.act g).toFun := by
      refine ⟨I₁.one, ?_⟩
      rw [I₁.act_one]
      rfl
    simp only [orbitBox, if_pos hone] at h
    split at h
    · rename_i hmem
      obtain ⟨g, hg⟩ := hmem
      exact ⟨g, perm_ext hg⟩
    · exact False.elim ((by decide : (0 : Int) ≠ 1) h)
  · rintro ⟨β, hconj⟩
    refine ⟨β, ?_, ?_, ?_, ?_, ?_, ?_, transport_contract β⟩
    · intro k f hf g₂ t
      obtain ⟨g₁, hg⟩ := hconj g₂
      have h := hf g₁ (fun r => β.invFun (t r))
      rw [← hg] at h
      change f (fun r => β.invFun ((I₂.act g₂).toFun (β.toFun (β.invFun (t r))))) =
        f (fun r => β.invFun (t r)) at h
      simpa only [transportBox, β.right_inv] using h
    · intro k f g h
      funext t
      have ht := congrFun h (fun r => β.toFun (t r))
      simpa only [transportBox, β.left_inv] using ht
    · intro k
      rfl
    · intro k f g
      rfl
    · intro k f g
      rfl
    · intro k r₁ r₂
      funext t
      have ht : β.invFun (t r₁) = β.invFun (t r₂) ↔ t r₁ = t r₂ :=
        (toEquiv β).symm.injective.eq_iff
      simp only [transportBox, deltaBox, ht]

private theorem permSign_id (n : Nat) : permSign (idPerm n) = false := by
  apply signUnit_injective
  rw [permSign_units]
  exact Equiv.Perm.sign_one

private theorem permSign_inv {n : Nat} (p : Perm n) :
    permSign (invPerm p) = permSign p := by
  apply signUnit_injective
  rw [permSign_units, permSign_units]
  exact Equiv.Perm.sign_inv (toEquiv p)

private theorem permSign_conj {n : Nat} (β p : Perm n) :
    permSign (conjPerm β p) = permSign p := by
  rw [conjPerm, permSign_mul, permSign_mul, permSign_inv]
  cases permSign β <;> cases permSign p <;> rfl

private def swapPerm {n : Nat} (x y : Fin n) : Perm n :=
  ofEquiv (Equiv.swap x y)

private theorem permSign_swap {n : Nat} {x y : Fin n} (h : x ≠ y) :
    permSign (swapPerm x y) = true := by
  apply signUnit_injective
  rw [permSign_units]
  exact Equiv.Perm.sign_swap h

private theorem conj_inv_conj {n : Nat} (β p : Perm n) :
    conjPerm β (conjPerm (invPerm β) p) = p := by
  apply perm_ext
  funext x
  simp [conjPerm, mulPerm, invPerm, β.left_inv]

private theorem sym_transitive (n : Nat) : IsTransitive (symInclusion n) := by
  intro x y
  exact ⟨swapPerm x y, Equiv.swap_apply_left x y⟩

private theorem sym_embeds {n : Nat} (I : CoreFreeInclusion n) :
    HasUnitalPlanarEmbedding (symInclusion n) I :=
  (embedding_iff _ _).2
    ⟨idPerm n, fun g => ⟨conjPerm (idPerm n) (I.act g), rfl⟩⟩

private theorem embeds_sym_iff {n : Nat} (I : CoreFreeInclusion n) :
    HasUnitalPlanarEmbedding I (symInclusion n) ↔
      ∀ σ : Perm n, ∃ g : I.Carrier, I.act g = σ := by
  rw [embedding_iff]
  constructor
  · rintro ⟨β, hβ⟩ σ
    obtain ⟨g, hg⟩ := hβ (conjPerm (invPerm β) σ)
    exact ⟨g, hg.symm.trans (conj_inv_conj β σ)⟩
  · intro h
    refine ⟨idPerm n, fun σ => ?_⟩
    obtain ⟨g, hg⟩ := h (conjPerm (idPerm n) σ)
    exact ⟨g, hg.symm⟩

private def altInclusion (n : Nat) : CoreFreeInclusion n where
  Carrier := AltPerm n
  one := ⟨idPerm n, permSign_id n⟩
  mul p q := ⟨mulPerm p.val q.val, by
    rw [permSign_mul, p.property, q.property]
    rfl⟩
  inv p := ⟨invPerm p.val, (permSign_inv p.val).trans p.property⟩
  act := Subtype.val
  act_one := rfl
  act_mul := fun _ _ => rfl
  act_inv := fun _ => rfl
  faithful := fun _ _ => Subtype.ext

private theorem alt_transitive {n : Nat} (hn : 3 ≤ n) :
    IsTransitive (altInclusion n) := by
  intro x y
  have hsmall : ({x, y} : Finset (Fin n)).card ≤ 2 := by
    calc
      _ ≤ ({y} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  have hcard : ({x, y} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hz' : z ≠ x ∧ z ≠ y := by simpa using hz
  let p := mulPerm (swapPerm y z) (swapPerm x z)
  have hp : permSign p = false := by
    change permSign (mulPerm (swapPerm y z) (swapPerm x z)) = false
    rw [permSign_mul, permSign_swap hz'.2.symm, permSign_swap hz'.1.symm]
    rfl
  refine ⟨⟨p, hp⟩, ?_⟩
  change Equiv.swap y z (Equiv.swap x z x) = y
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right]

private theorem alt_embeds_iff {n : Nat} (I : CoreFreeInclusion n) :
    HasUnitalPlanarEmbedding (altInclusion n) I ↔
      ∀ g : I.Carrier, permSign (I.act g) = false := by
  rw [embedding_iff]
  constructor
  · rintro ⟨β, hβ⟩ g
    obtain ⟨p, hp⟩ := hβ g
    rw [← permSign_conj β (I.act g), hp]
    exact p.property
  · intro h
    refine ⟨idPerm n, fun g => ?_⟩
    let p := conjPerm (idPerm n) (I.act g)
    exact ⟨⟨p, (permSign_conj _ _).trans (h g)⟩, rfl⟩

private theorem alt_not_embeds_sym {n : Nat} (hn : 2 ≤ n) :
    ¬ HasUnitalPlanarEmbedding (altInclusion n) (symInclusion n) := by
  intro h
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨1, by omega⟩
  have hxy : x ≠ y := by
    intro he
    have he' : (0 : Nat) = 1 := congrArg Fin.val he
    exact (by decide : (0 : Nat) ≠ 1) he'
  have hp : permSign (swapPerm x y) = false := (alt_embeds_iff _).1 h (swapPerm x y)
  rw [permSign_swap hxy] at hp
  cases hp

end OMA.S_mo_336807

theorem OMA.solution : type_of% @OMA.S_mo_336807.main := by
  intro n
  refine ⟨embedding_iff, sym_transitive n, fun I => ⟨sym_embeds I, embeds_sym_iff I⟩, ?_⟩
  exact ⟨altInclusion n, ⟨rfl, fun _ => rfl⟩, alt_transitive, alt_embeds_iff,
    alt_not_embeds_sym⟩
