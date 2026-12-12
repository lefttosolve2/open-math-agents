import OMAStatements.S_mo_336807
import Mathlib.GroupTheory.Perm.Fin

open OMA.S_mo_336807
open scoped BigOperators

namespace OMA.P_mo_336807

def equiv {n : Nat} (p : Perm n) : Equiv.Perm (Fin n) :=
  ⟨p.toFun, p.invFun, p.left_inv, p.right_inv⟩

def perm {n : Nat} (p : Equiv.Perm (Fin n)) : Perm n :=
  ⟨p, p.symm, p.left_inv, p.right_inv⟩

theorem perm_ext {n : Nat} {p q : Perm n} (h : p.toFun = q.toFun) : p = q := by
  have hi : p.invFun = q.invFun := funext fun x => by
    calc
      p.invFun x = p.invFun (q.toFun (q.invFun x)) := by rw [q.right_inv]
      _ = q.invFun x := by rw [← h, p.left_inv]
  cases p
  cases q
  cases h
  cases hi
  rfl

theorem sum_aux {n : Nat} (f : Fin n → Int) (m : Nat) (hm : m ≤ n) :
    sumFinAux f m hm = ∑ i : Fin m, f (Fin.castLE hm i) := by
  induction m with
  | zero => simp [sumFinAux]
  | succ m ih => rw [sumFinAux, Fin.sum_univ_castSucc, ih]; rfl

theorem embedding {n : Nat} (I J : CoreFreeInclusion n) :
    HasUnitalPlanarEmbedding I J ↔
      ∃ b : Perm n, ∀ j : J.Carrier, ∃ i : I.Carrier, conjPerm b (J.act j) = I.act i := by
  classical
  constructor
  · rintro ⟨b, h, _⟩
    let f : BoxTensor n n := fun t => if ∃ i : I.Carrier, t = (I.act i).toFun then 1 else 0
    have hf : IsInvariantBox I f := by
      intro i t
      unfold f
      congr 1
      apply propext
      constructor
      · rintro ⟨j, hj⟩
        refine ⟨I.mul (I.inv i) j, ?_⟩
        rw [I.act_mul, I.act_inv]
        exact funext fun x => by
          have hx := congrFun hj x
          exact (I.act i).left_inv (t x) |>.symm.trans (congrArg (I.act i).invFun hx)
      · rintro ⟨j, rfl⟩
        exact ⟨I.mul i j, by rw [I.act_mul]; rfl⟩
    refine ⟨b, fun j => ?_⟩
    have hj := h n f hf j b.toFun
    have hone : f (fun x => b.invFun (b.toFun x)) = 1 := by
      simp only [b.left_inv, f, if_pos (show ∃ i : I.Carrier, (fun x => x) = (I.act i).toFun from
        ⟨I.one, by rw [I.act_one]; rfl⟩)]
    change f (conjPerm b (J.act j)).toFun = f (fun x => b.invFun (b.toFun x)) at hj
    rw [hone] at hj
    obtain ⟨i, hi⟩ : ∃ i : I.Carrier, (conjPerm b (J.act j)).toFun = (I.act i).toFun := by
      by_contra hn
      simp [f, hn] at hj
    exact ⟨i, perm_ext hi⟩
  · rintro ⟨b, h⟩
    refine ⟨b, ?_, ?_, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, ?_⟩
    · intro k f hf j t
      obtain ⟨i, hi⟩ := h j
      have ht (x : Fin n) : (I.act i).toFun (b.invFun x) = b.invFun ((J.act j).toFun x) := by
        rw [← hi]
        change b.invFun ((J.act j).toFun (b.toFun (b.invFun x))) = _
        rw [b.right_inv]
      simpa only [transportBox, ht] using hf i (fun r => b.invFun (t r))
    · intro k f g hfg
      funext t
      simpa only [transportBox, b.left_inv] using congrFun hfg (fun r => b.toFun (t r))
    · intro k r s
      funext t
      have hb : Function.Injective b.invFun := (equiv b).symm.injective
      simp [transportBox, deltaBox, hb.eq_iff]
    · intro f g
      funext t
      let h : Fin n → Int := fun z =>
        f (fun r => if r.val = 0 then b.invFun (t ⟨0, by decide⟩) else z) *
        g (fun r => if r.val = 0 then z else b.invFun (t ⟨1, by decide⟩))
      have hh : (contractBox2 (transportBox b f) (transportBox b g)) t =
          sumFin (fun z => h (b.invFun z)) := by
        simp only [contractBox2, transportBox, h, apply_ite]
      rw [hh]
      change sumFin h = _
      simp only [sumFin, sum_aux, Fin.castLE_refl]
      exact ((equiv b).symm.sum_comp h).symm

def unitSign (b : Bool) : Intˣ := if b then -1 else 1

theorem xor_prod (f : Nat → Bool) (m : Nat) :
    unitSign (xorNat f m) = ∏ i : Fin m, unitSign (f i.val) := by
  induction m with
  | zero => simp [xorNat, unitSign]
  | succ m ih =>
    rw [xorNat, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ← ih]
    cases xorNat f m <;> cases f m <;> decide

theorem even_iff {n : Nat} (p : Perm n) : permSign p = false ↔ (equiv p).sign = 1 := by
  have h : unitSign (permSign p) = (equiv p).sign := by
    unfold permSign
    simp only [xor_prod, Equiv.Perm.sign_eq_prod_prod_Ioi, ← Finset.filter_lt_eq_Ioi,
      Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    by_cases hij : i < j
    · have hp : p.toFun i ≠ p.toFun j := (equiv p).injective.ne hij.ne
      have hi : i.val < j.val ∧ j.val < n := ⟨hij, j.isLt⟩
      rw [dif_pos hi, if_pos hij]
      change unitSign (decide (p.toFun j < p.toFun i)) =
        (if p.toFun i < p.toFun j then 1 else -1)
      obtain hp | hp := lt_or_gt_of_ne hp
      · simp [unitSign, hp, hp.not_gt]
      · simp [unitSign, hp, hp.not_gt]
    · have hi : ¬(i.val < j.val ∧ j.val < n) := fun h => hij h.1
      rw [dif_neg hi, if_neg hij]
      rfl
  rw [← h]
  cases permSign p <;> decide

end OMA.P_mo_336807

open OMA.P_mo_336807

theorem OMA.solution : type_of% @OMA.S_mo_336807.main := by
  intro n
  refine ⟨embedding, ?_, ?_, ?_⟩
  · intro x y
    exact ⟨perm (Equiv.swap x y), Equiv.swap_apply_left x y⟩
  · intro I
    simp only [embedding]
    refine ⟨⟨idPerm n, fun j => ⟨conjPerm (idPerm n) (I.act j), rfl⟩⟩, ?_⟩
    constructor
    · rintro ⟨b, hb⟩ p
      obtain ⟨i, hi⟩ := hb (mulPerm b (mulPerm p (invPerm b)))
      exact ⟨i, hi.symm.trans (perm_ext (funext fun x => by
        change b.invFun (b.toFun (p.toFun (b.invFun (b.toFun x)))) = p.toFun x
        simp only [b.left_inv]))⟩
    · exact fun h => ⟨idPerm n, fun p => let ⟨i, hi⟩ := h (conjPerm (idPerm n) p); ⟨i, hi.symm⟩⟩
  · let A : CoreFreeInclusion n :=
      ⟨AltPerm n, ⟨idPerm n, (even_iff _).2 (by change Equiv.Perm.sign 1 = 1; simp)⟩,
        fun p q => ⟨mulPerm p.val q.val, (even_iff _).2 (by
          change ((equiv p.val) * (equiv q.val)).sign = 1
          simp [(even_iff _).1 p.property, (even_iff _).1 q.property])⟩,
        fun p => ⟨invPerm p.val, (even_iff _).2 (by
          change (equiv p.val)⁻¹.sign = 1
          simpa using (even_iff _).1 p.property)⟩,
        Subtype.val, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => Subtype.ext⟩
    have hc (b p : Perm n) : (equiv (conjPerm b p)).sign = (equiv p).sign := by
      change ((equiv b)⁻¹ * ((equiv p) * (equiv b))).sign = _
      rw [map_mul, map_mul, ← mul_assoc, mul_comm _ (Equiv.Perm.sign (equiv p)), mul_assoc,
        ← map_mul, inv_mul_cancel, map_one, mul_one]
    refine ⟨A, ⟨rfl, fun _ => rfl⟩, ?_, ?_, ?_⟩
    · intro hn x y
      by_cases hxy : x = y
      · exact ⟨A.one, hxy⟩
      have hcard : ({x, y} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
        simpa [Finset.card_insert_of_notMem, hxy] using (show 2 < n by omega)
      obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      obtain ⟨hzx, hzy⟩ : z ≠ x ∧ z ≠ y := by simpa using hz
      refine ⟨⟨perm (Equiv.swap x y * Equiv.swap y z), (even_iff _).2 ?_⟩, ?_⟩
      · change (Equiv.swap x y * Equiv.swap y z).sign = 1
        simp [Equiv.Perm.sign_swap hxy, Equiv.Perm.sign_swap hzy.symm]
      · change Equiv.swap x y (Equiv.swap y z x) = y
        rw [Equiv.swap_apply_of_ne_of_ne hxy hzx.symm, Equiv.swap_apply_left]
    · intro I
      rw [embedding]
      constructor
      · rintro ⟨b, hb⟩ j
        obtain ⟨i, hi⟩ := hb j
        apply (even_iff _).2
        rw [← hc b, hi]
        exact (even_iff _).1 i.property
      · intro h
        exact ⟨idPerm n, fun j => ⟨⟨conjPerm (idPerm n) (I.act j),
          (even_iff _).2 (by rw [hc]; exact (even_iff _).1 (h j))⟩, rfl⟩⟩
    · intro hn he
      obtain ⟨b, hb⟩ := (embedding A (symInclusion n)).1 he
      let x : Fin n := ⟨0, by omega⟩
      let y : Fin n := ⟨1, by omega⟩
      have hxy : x ≠ y := by intro e; have := congrArg Fin.val e; simp [x, y] at this
      obtain ⟨i, hi⟩ := hb (perm (Equiv.swap x y))
      have hs := (even_iff _).1 i.property
      change conjPerm b (perm (Equiv.swap x y)) = i.val at hi
      rw [← hi, hc] at hs
      change (Equiv.swap x y).sign = 1 at hs
      simpa [Equiv.Perm.sign_swap hxy] using hs
