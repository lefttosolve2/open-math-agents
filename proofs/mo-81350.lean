import OMAStatements.S_mo_81350
import Mathlib

open scoped BigOperators
open OMA.S_mo_81350

namespace OMA.Mo81350Aux

private theorem sum_eq {R : Type} [CommRing R] {n : ℕ} (f : Fin n → R) :
    finSum n f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc]; rfl

private def actionHom {m : ℕ} {G : FinGroup m} {S : Type} [CommRing S]
    (α : RingAction G S) (g : Fin m) : S →+* S where
  toFun := α.act g
  map_zero' := α.act_zero g
  map_one' := α.act_one_ring g
  map_add' := α.act_add g
  map_mul' := α.act_mul_ring g

private def incl {m : ℕ} {G : FinGroup m} {S : Type} [CommRing S]
    (α : RingAction G S) : InvSubring G S α →+* S where
  toFun := invIncl
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def asHom {A B : Type} [CommRing A] [CommRing B]
    (j : RingHomMap A B) : A →+* B where
  toFun := j.toFun
  map_zero' := j.map_zero
  map_one' := j.map_one
  map_add' := j.map_add
  map_mul' := j.map_mul

private def shift {m : ℕ} (G : FinGroup m) (g : Fin m) (left : Bool) : Equiv.Perm (Fin m) :=
  if left then
    { toFun := G.mul g
      invFun := G.mul (G.inv g)
      left_inv := fun i => by rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul]
      right_inv := fun i => by rw [← G.mul_assoc, G.mul_inv_cancel, G.one_mul] }
  else
    { toFun := fun i => G.mul i g
      invFun := fun i => G.mul i (G.inv g)
      left_inv := fun i => by dsimp; rw [G.mul_assoc, G.mul_inv_cancel, G.mul_one]
      right_inv := fun i => by dsimp; rw [G.mul_assoc, G.inv_mul_cancel, G.mul_one] }

section Reynolds

variable {m : ℕ} {G : FinGroup m} {S : Type} [CommRing S] (α : RingAction G S)

private def reynolds (u : S) (hu : (m : S) * u = 1) (x : S) :
    InvSubring G S α :=
  ⟨u * ∑ i, α.act i x, fun g => by
    let h := actionHom α g
    have hu' : h u = u := by
      have hh := congrArg h hu
      simp only [map_mul, map_natCast, map_one] at hh
      calc
        h u = ((m : S) * u) * h u := by rw [hu, one_mul]
        _ = u * ((m : S) * h u) := by ac_rfl
        _ = u := by rw [hh, mul_one]
    change h (u * ∑ i, α.act i x) = _
    rw [map_mul, hu', map_sum]
    congr 1
    simp_rw [show ∀ i, h (α.act i x) = α.act (G.mul g i) x from
      fun i => (α.act_mul g i x).symm]
    exact Equiv.sum_comp (shift G g true) (fun i => α.act i x)⟩

private theorem reynolds_add (u : S) (hu : (m : S) * u = 1) (x y : S) :
    reynolds α u hu (x + y) = reynolds α u hu x + reynolds α u hu y := by
  apply Subtype.ext
  change u * (∑ i, α.act i (x + y)) =
    u * (∑ i, α.act i x) + u * (∑ i, α.act i y)
  simp_rw [α.act_add, Finset.sum_add_distrib, mul_add]

private theorem reynolds_zero (u : S) (hu : (m : S) * u = 1) :
    reynolds α u hu 0 = 0 := by
  apply Subtype.ext
  change u * (∑ i, α.act i 0) = 0
  simp [α.act_zero]

private theorem reynolds_mul (u : S) (hu : (m : S) * u = 1)
    (a : InvSubring G S α) (x : S) :
    reynolds α u hu (invIncl a * x) = a * reynolds α u hu x := by
  apply Subtype.ext
  change u * (∑ i, α.act i (a.val * x)) = a.val * (u * ∑ i, α.act i x)
  simp_rw [α.act_mul_ring, a.property, ← Finset.mul_sum]
  ac_rfl

private theorem reynolds_split (u : S) (hu : (m : S) * u = 1)
    (a : InvSubring G S α) : reynolds α u hu (invIncl a) = a := by
  apply Subtype.ext
  change u * (∑ i, α.act i a.val) = a.val
  simp_rw [a.property]
  simp [nsmul_eq_mul, ← mul_assoc, mul_comm u (m : S), hu]

private theorem reynolds_action (u : S) (hu : (m : S) * u = 1) (g : Fin m) (x : S) :
    reynolds α u hu (α.act g x) = reynolds α u hu x := by
  apply Subtype.ext
  change u * (∑ i, α.act i (α.act g x)) = u * (∑ i, α.act i x)
  congr 1
  simp_rw [← α.act_mul]
  exact Equiv.sum_comp (shift G g false) (fun i => α.act i x)

end Reynolds

section Orbit

open Polynomial

private theorem eval_ofFn {S : Type} [CommRing S] {n : ℕ} (a : Fin n → S) (x : S) :
    polyEval (List.ofFn a) x = ∑ i : Fin n, a i * x ^ (i : ℕ) := by
  induction n with
  | zero => simp [polyEval]
  | succ n ih =>
    rw [List.ofFn_succ, polyEval, ih, Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    ac_rfl

private theorem orbit {m : ℕ} {G : FinGroup m} {S : Type} [CommRing S]
    (α : RingAction G S) (x : S) :
    ∃ q : List (InvSubring G S α),
      IsMonicPoly q m ∧ polyEval (q.map invIncl) x = 0 := by
  rcases subsingleton_or_nontrivial S with h | h
  · exact ⟨List.replicate m 0 ++ [1], ⟨by simp, by simp⟩, Subsingleton.elim _ _⟩
  let p : S[X] := ∏ g : Fin m, (X - C (α.act g x))
  have hm : p.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hn : p.natDegree = m := by
    change (∏ g : Fin m, (X - C (α.act g x))).natDegree = m
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp
  have hmap (g : Fin m) : p.map (actionHom α g) = p := by
    change Polynomial.mapRingHom (actionHom α g) (∏ i : Fin m, (X - C (α.act i x))) = _
    rw [map_prod]
    change (∏ i : Fin m, (X - C (α.act i x)).map (actionHom α g)) = _
    simp only [Polynomial.map_sub, map_X, map_C]
    simp_rw [show ∀ i, actionHom α g (α.act i x) = α.act (G.mul g i) x from
      fun i => (α.act_mul g i x).symm]
    exact Equiv.prod_comp (shift G g true) (fun i => X - C (α.act i x))
  let a (i : Fin (m + 1)) : InvSubring G S α :=
    ⟨p.coeff i, fun g => by
      change actionHom α g (p.coeff i) = _
      rw [← coeff_map, hmap]⟩
  refine ⟨List.ofFn a, ⟨List.length_ofFn, ?_⟩, ?_⟩
  · rw [List.ofFn_succ']
    simp
    apply Subtype.ext
    change p.coeff m = 1
    rw [← hn]
    exact hm
  · rw [List.map_ofFn, eval_ofFn]
    change (∑ i : Fin (m + 1), p.coeff i * x ^ (i : ℕ)) = 0
    rw [Fin.sum_univ_eq_sum_range (fun i => p.coeff i * x ^ i)]
    rw [← eval_eq_sum_range' (p := p) (by omega)]
    change (∏ g : Fin m, (X - C (α.act g x))).eval x = 0
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ G.one) (by simp [α.act_one])

end Orbit

section Ideals

variable {A B : Type} [CommRing A] [CommRing B]

private theorem dot_map (j : A →+* B) (cs xs : List A) :
    listDot (cs.map j) (xs.map j) = j (listDot cs xs) := by
  induction xs generalizing cs with
  | nil => cases cs <;> simp [listDot]
  | cons x xs ih => cases cs <;> simp [listDot, ih]

private theorem ideal_map (j : A →+* B) {xs : List A} {a : A} (h : InIdeal xs a) :
    InIdeal (xs.map j) (j a) := by
  obtain ⟨cs, h, rfl⟩ := h
  exact ⟨cs.map j, by simpa, (dot_map j cs xs).symm⟩

private theorem regular_contract (j : A →+* B) (xs : List A)
    (hc : ∀ (ys : List A) (a : A), InIdeal (ys.map j) (j a) → InIdeal ys a)
    (h : IsRegularSeq (xs.map j)) : IsRegularSeq xs := by
  refine ⟨fun h1 => h.1 (by simpa using ideal_map j h1), ?_⟩
  intro i a ha
  apply hc
  have hh := h.2 ⟨i.val, by simp⟩ (j a)
  have he : (xs.map j).get ⟨i.val, by simp⟩ = j (xs.get i) := by simp
  rw [he, ← List.map_take] at hh
  exact hh (by simpa using ideal_map j ha)

private theorem listDot_transfer (j : A →+* B) (ρ : B → A)
    (hz : ρ 0 = 0) (ha : ∀ x y, ρ (x + y) = ρ x + ρ y)
    (hm : ∀ a x, ρ (j a * x) = a * ρ x) (cs : List B) (xs : List A) :
    ρ (listDot cs (xs.map j)) = listDot (cs.map ρ) xs := by
  induction xs generalizing cs with
  | nil => cases cs <;> simp [listDot, hz]
  | cons x xs ih =>
    cases cs with
    | nil => simp [listDot, hz]
    | cons c cs =>
      simp only [List.map_cons, listDot, ha, ih]
      rw [mul_comm c, hm, mul_comm x]

private theorem ideal_transfer (j : A →+* B) (ρ : B → A)
    (hz : ρ 0 = 0) (ha : ∀ x y, ρ (x + y) = ρ x + ρ y)
    (hm : ∀ a x, ρ (j a * x) = a * ρ x) {xs : List A} {b : B}
    (h : InIdeal (xs.map j) b) : InIdeal xs (ρ b) := by
  obtain ⟨cs, hc, rfl⟩ := h
  exact ⟨cs.map ρ, by simpa using hc, listDot_transfer j ρ hz ha hm cs xs⟩

private theorem ideal_cons (x : A) (xs : List A) (a : A) :
    InIdeal (x :: xs) a ↔ ∃ c b, InIdeal xs b ∧ a = c * x + b := by
  constructor
  · rintro ⟨cs, h, rfl⟩
    cases cs with
    | nil => simp at h
    | cons c cs => exact ⟨c, listDot cs xs, ⟨cs, by simpa using h, rfl⟩, rfl⟩
  · rintro ⟨c, _, ⟨cs, h, rfl⟩, rfl⟩
    exact ⟨c :: cs, by simp [h], rfl⟩

private theorem ideal_zero (xs : List A) : InIdeal xs 0 := by
  induction xs with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons x xs ih => exact (ideal_cons x xs 0).2 ⟨0, 0, ih, by simp⟩

private theorem ideal_add (xs : List A) {a b : A} (ha : InIdeal xs a)
    (hb : InIdeal xs b) : InIdeal xs (a + b) := by
  induction xs generalizing a b with
  | nil =>
    obtain ⟨cs, h, rfl⟩ := ha
    obtain ⟨ds, h', rfl⟩ := hb
    cases cs <;> cases ds <;> simp_all [listDot, InIdeal]
  | cons x xs ih =>
    obtain ⟨c, u, hu, rfl⟩ := (ideal_cons x xs a).1 ha
    obtain ⟨d, v, hv, rfl⟩ := (ideal_cons x xs b).1 hb
    exact (ideal_cons x xs _).2 ⟨c + d, u + v, ih hu hv, by ring⟩

private theorem ideal_mul (xs : List A) {a : A} (b : A) (ha : InIdeal xs a) :
    InIdeal xs (b * a) := by
  induction xs generalizing a with
  | nil =>
    obtain ⟨cs, h, rfl⟩ := ha
    cases cs <;> simp_all [listDot, InIdeal]
  | cons x xs ih =>
    obtain ⟨c, u, hu, rfl⟩ := (ideal_cons x xs a).1 ha
    exact (ideal_cons x xs _).2 ⟨b * c, b * u, ih hu, by ring⟩

private theorem ideal_sum (xs : List A) {ι : Type} (s : Finset ι) (f : ι → A)
    (h : ∀ k ∈ s, InIdeal xs (f k)) : InIdeal xs (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ideal_zero xs
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    exact ideal_add xs (h k (by simp)) (ih fun i hi => h i (by simp [hi]))

end Ideals

section Koszul

private theorem count_cons {n : ℕ} (b : Bool) (s : Fin n → Bool)
    (k : ℕ) (hk : k ≤ n) :
    countBelowAux (k + 1) (Nat.succ_le_succ hk) (Fin.cons b s) =
      countBelowAux k hk s + (if b then 1 else 0) := by
  induction k with
  | zero =>
    change countBelowAux 0 _ (Fin.cons b s) +
      (if Fin.cons (α := fun _ => Bool) b s 0 then 1 else 0) = _
    simp [countBelowAux]
  | succ k ih =>
    rw [countBelowAux, ih (Nat.le_of_succ_le hk), countBelowAux]
    change _ + (if Fin.cons (α := fun _ => Bool) b s (Fin.succ ⟨k, hk⟩) then 1 else 0) = _
    simp only [Fin.cons_succ]
    omega

private theorem insert_zero {n : ℕ} (b : Bool) (s : Fin n → Bool) :
    bitInsert (Fin.cons b s) 0 = Fin.cons true s := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [bitInsert]
  · simp [bitInsert]

private theorem insert_succ {n : ℕ} (b : Bool) (s : Fin n → Bool) (i : Fin n) :
    bitInsert (Fin.cons b s) i.succ = Fin.cons b (bitInsert s i) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [bitInsert, Ne.symm (Fin.succ_ne_zero i)]
  · simp [bitInsert]

private theorem sign_succ {B : Type} [CommRing B] (k : ℕ) :
    negOnePow (B := B) (k + 1) = -negOnePow k := by
  unfold negOnePow
  split <;> split <;> first | omega | simp

private abbrev D {B : Type} [CommRing B] {n : ℕ}
    (w : Fin n → B) (c : (Fin n → Bool) → B) :=
  koszulDiff w id c

private theorem d_scale {B : Type} [CommRing B] {n : ℕ} (w : Fin n → B)
    (c : (Fin n → Bool) → B) (a : B) (s : Fin n → Bool) :
    D w (fun t => a * c t) s = a * D w c s := by
  simp only [D, koszulDiff, sum_eq, Finset.mul_sum, id_eq]
  apply Finset.sum_congr rfl
  intro i hi
  split <;> first | rw [mul_zero] | ac_rfl

private theorem d_cons_false {B : Type} [CommRing B] {n : ℕ}
    (w : Fin (n + 1) → B) (c : (Fin (n + 1) → Bool) → B) (s : Fin n → Bool) :
    D w c (Fin.cons false s) =
      w 0 * c (Fin.cons true s) + D (fun i => w i.succ) (fun t => c (Fin.cons false t)) s := by
  simp only [D, koszulDiff, sum_eq, id_eq]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, if_false, insert_zero,
    show ∀ t : Fin (n + 1) → Bool, countBelow t 0 = 0 from fun _ => rfl,
    show negOnePow (B := B) 0 = 1 from rfl, one_mul, insert_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hc : countBelow (Fin.cons false s) i.succ = countBelow s i := by
    simpa [countBelow] using count_cons false s i.val (Nat.le_of_lt i.isLt)
  rw [hc]

private theorem d_cons_true {B : Type} [CommRing B] {n : ℕ}
    (w : Fin (n + 1) → B) (c : (Fin (n + 1) → Bool) → B) (s : Fin n → Bool) :
    D w c (Fin.cons true s) =
      -D (fun i => w i.succ) (fun t => c (Fin.cons true t)) s := by
  simp only [D, koszulDiff, sum_eq, id_eq]
  rw [Fin.sum_univ_succ, ← Finset.sum_neg_distrib]
  simp only [Fin.cons_zero, Fin.cons_succ, if_true, zero_add, insert_succ]
  apply Finset.sum_congr rfl
  intro i hi
  have hc : countBelow (Fin.cons true s) i.succ = countBelow s i + 1 := by
    simpa [countBelow] using count_cons true s i.val (Nat.le_of_lt i.isLt)
  rw [hc, sign_succ]
  split <;> simp

private theorem d_add {B : Type} [CommRing B] {n : ℕ} (w : Fin n → B)
    (c e : (Fin n → Bool) → B) (s : Fin n → Bool) :
    D w (fun t => c t + e t) s = D w c s + D w e s := by
  simp only [D, koszulDiff, sum_eq, id_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  split <;> simp [mul_add]

private theorem d_squared {B : Type} [CommRing B] {n : ℕ} (w : Fin n → B)
    (c : (Fin n → Bool) → B) (s : Fin n → Bool) : D w (D w c) s = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Fin.cons_self_tail s]
    let v : Fin n → B := fun i => w i.succ
    let a (b : Bool) (t : Fin n → Bool) := c (Fin.cons b t)
    cases s 0
    · rw [d_cons_false, d_cons_true]
      simp_rw [d_cons_false]
      change w 0 * -D v (a true) (Fin.tail s) +
        D v (fun t => w 0 * a true t + D v (a false) t) (Fin.tail s) = 0
      rw [d_add, d_scale, ih, add_zero, mul_neg, neg_add_cancel]
    · rw [d_cons_true]
      simp_rw [d_cons_true]
      change -D v (fun t => -D v (a true) t) (Fin.tail s) = 0
      simp only [← neg_one_mul (D v (a true) _)]
      rw [d_scale, ih, mul_zero, neg_zero]

private theorem d_transfer {A B : Type} [CommRing A] [CommRing B]
    (j : A →+* B) (ρ : B → A) (hz : ρ 0 = 0)
    (ha : ∀ x y, ρ (x + y) = ρ x + ρ y)
    (hm : ∀ a x, ρ (j a * x) = a * ρ x)
    {n : ℕ} (f : Fin n → A) (c : (Fin n → Bool) → B) (s : Fin n → Bool) :
    ρ (koszulDiff f j c s) = D f (fun t => ρ (c t)) s := by
  let ra : B →+ A := ⟨⟨ρ, hz⟩, ha⟩
  simp only [D, koszulDiff, sum_eq, id_eq]
  change ra (∑ i, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change ρ (if s i then 0 else _) = _
  split
  · exact hz
  · rw [show negOnePow (B := B) (countBelow s i) =
        j (negOnePow (countBelow s i)) by unfold negOnePow; split <;> simp,
      ← map_mul, hm]

private theorem exact_contract {A B : Type} [CommRing A] [CommRing B]
    (j : A →+* B) (ρ : B → A) (hz : ρ 0 = 0)
    (ha : ∀ x y, ρ (x + y) = ρ x + ρ y)
    (hm : ∀ a x, ρ (j a * x) = a * ρ x) (hr : ∀ a, ρ (j a) = a)
    {n q : ℕ} (f : Fin n → A)
    (h : IsKoszulExactAt f j q) : IsKoszulExactAt f id q := by
  intro c hc hdc
  have he (s : Fin n → Bool) : koszulDiff f j (fun t => j (c t)) s = j (D f c s) := by
    simp only [D, koszulDiff, sum_eq, map_sum, id_eq]
    apply Finset.sum_congr rfl
    intro i hi
    split
    · simp
    · simp only [map_mul]
      congr 2
      unfold negOnePow
      split <;> simp
  obtain ⟨b, hb, hdb⟩ := h (fun t => j (c t))
    (fun s hs => by change j (c s) = 0; rw [hc s hs, map_zero])
    (fun s => by rw [he, show D f c s = 0 from hdc s, map_zero])
  refine ⟨fun t => ρ (b t), fun s hs => by change ρ (b s) = 0; rw [hb s hs, hz], fun s => ?_⟩
  change D f (fun t => ρ (b t)) s = c s
  rw [← d_transfer j ρ hz ha hm, hdb, hr]

end Koszul

section Basis

variable {P S : Type} [CommRing P] [CommRing S] {r : ℕ} {j : RingHomMap P S}
    (F : FreeModuleBasis j r)

private def assemble (c : Fin r → P) : S :=
  ∑ k, asHom j (c k) * F.basis k

private theorem assemble_add (c d : Fin r → P) :
    assemble F (fun k => c k + d k) = assemble F c + assemble F d := by
  simp [assemble, add_mul, Finset.sum_add_distrib]

private theorem assemble_scale (p : P) (c : Fin r → P) :
    assemble F (fun k => p * c k) = asHom j p * assemble F c := by
  simp [assemble, mul_assoc, Finset.mul_sum]

private theorem assemble_repr (x : S) : assemble F (F.coord x) = x := by
  rw [assemble, ← sum_eq]
  exact (F.repr x).symm

private theorem assemble_inj : Function.Injective (assemble F) := by
  intro c d h
  have hh : assemble F (fun k => c k - d k) = 0 := by
    unfold assemble at *
    simp [sub_mul, Finset.sum_sub_distrib, h]
  funext k
  apply sub_eq_zero.mp
  apply F.coord_unique (fun k => c k - d k)
  rw [assemble, ← sum_eq] at hh
  exact hh

private theorem coord_zero (k : Fin r) : F.coord 0 k = 0 := by
  have h : F.coord 0 = fun _ => 0 :=
    assemble_inj F (by rw [assemble_repr]; simp [assemble])
  exact congrFun h k

private theorem coord_add (x y : S) (k : Fin r) :
    F.coord (x + y) k = F.coord x k + F.coord y k := by
  have h : F.coord (x + y) = fun k => F.coord x k + F.coord y k :=
    assemble_inj F (by rw [assemble_repr, assemble_add, assemble_repr, assemble_repr])
  exact congrFun h k

private theorem coord_scale (p : P) (x : S) (k : Fin r) :
    F.coord (asHom j p * x) k = p * F.coord x k := by
  have h : F.coord (asHom j p * x) = fun k => p * F.coord x k :=
    assemble_inj F (by rw [assemble_repr, assemble_scale, assemble_repr])
  exact congrFun h k

private theorem coord_basis (k : Fin r) : F.coord (F.basis k) k = 1 := by
  have h : F.coord (F.basis k) = fun i => if i = k then 1 else 0 := by
    apply assemble_inj F
    rw [assemble_repr]
    simp [assemble, apply_ite, ite_mul]
  simpa using congrFun h k

private theorem ideal_coords (xs : List P) (s : S) :
    InIdeal (xs.map (asHom j)) s ↔ ∀ k, InIdeal xs (F.coord s k) := by
  constructor
  · intro h k
    exact ideal_transfer (asHom j) (fun x => F.coord x k)
      (coord_zero F k) (fun x y => coord_add F x y k)
      (fun p x => coord_scale F p x k) h
  · intro h
    rw [← assemble_repr F s]
    apply ideal_sum
    intro k hk
    rw [mul_comm]
    exact ideal_mul _ _ (ideal_map (asHom j) (h k))

include F in
private theorem regular_extend (hr : 0 < r) (xs : List P) (h : IsRegularSeq xs) :
    IsRegularSeq (xs.map (asHom j)) := by
  constructor
  · intro hh
    let k : Fin r := ⟨0, hr⟩
    have hb : InIdeal (xs.map (asHom j)) (F.basis k) := by
      simpa using ideal_mul _ (F.basis k) hh
    have hk := (ideal_coords F xs _).1 hb k
    rw [coord_basis] at hk
    exact h.1 hk
  · intro i s hs
    let i' : Fin xs.length := ⟨i.val, by simpa using i.isLt⟩
    have he : (xs.map (asHom j)).get i = asHom j (xs.get i') := by simp [i']
    rw [he, ← List.map_take] at hs
    rw [← List.map_take]
    apply (ideal_coords F (xs.take i.val) s).2
    intro k
    have hk := (ideal_coords F (xs.take i.val) _).1 hs k
    rw [coord_scale] at hk
    exact h.2 i' _ hk

end Basis

end OMA.Mo81350Aux

open OMA.Mo81350Aux

theorem OMA.solution : type_of% @OMA.S_mo_81350.main := by
  intro m G S _ α u hu
  let R := InvSubring G S α
  let ρ := reynolds α u hu
  let jR := incl α
  have ha : ∀ x y, ρ (x + y) = ρ x + ρ y := reynolds_add α u hu
  have hz := reynolds_zero α u hu
  have hm : ∀ (a : R) x, ρ (jR a * x) = a * ρ x := reynolds_mul α u hu
  have hs : ∀ a : R, ρ (jR a) = a := reynolds_split α u hu
  have hc (xs : List R) (a : R) :
      InIdeal (xs.map jR) (jR a) → InIdeal xs a := by
    intro h
    have hh := ideal_transfer jR ρ hz ha hm h
    rwa [hs] at hh
  refine ⟨?_, orbit α, ⟨?_, fun xs => regular_contract jR xs hc⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · refine ⟨ρ, ha, hz, hm, hs, reynolds_action α u hu, ?_⟩
    intro x
    let k := x - jR (ρ x)
    have he : x = jR (ρ x) + k := by dsimp [k]; abel
    have hk : ρ k = 0 := by
      apply add_left_cancel (a := ρ x)
      calc
        ρ x + ρ k = ρ (jR (ρ x) + k) := by rw [ha, hs]
        _ = ρ x + 0 := by rw [← he, add_zero]
    refine ⟨ρ x, k, hk, he, ?_⟩
    intro a' k' hk' he'
    change x = jR a' + k' at he'
    have h' := congrArg ρ he'
    rw [ha, hs, hk', add_zero] at h'
    exact ⟨h'.symm, add_left_cancel (a := jR a') (by rw [← he', ← h', ← he])⟩
  · intro xs a
    exact ⟨hc xs a, ideal_map jR⟩
  · intro d f c s
    exact d_squared (fun i => jR (f i)) c s
  · intro d f c s
    exact d_squared f c s
  · intro d q f h
    exact exact_contract jR ρ hz ha hm hs f h
  · intro P _ j r hr F
    let proj (c : Fin r → P) := ρ (assemble F c)
    let sect (a : R) := F.coord (jR a)
    have hj (p : P) : asHom (compInvIncl j) p = jR (j.toFun p) := rfl
    refine ⟨⟨proj, sect, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro c d
      change ρ (assemble F _) = ρ (assemble F c) + ρ (assemble F d)
      rw [assemble_add, ha]
    · intro p c
      change ρ (assemble F _) = j.toFun p * ρ (assemble F c)
      rw [assemble_scale, hj, hm]
    · intro a b k
      change F.coord (jR (a + b)) k = _
      rw [map_add, coord_add]
    · intro p a k
      change F.coord (jR (j.toFun p * a)) k = _
      rw [map_mul, ← hj, coord_scale]
    · intro a
      change ρ (assemble F (F.coord (jR a))) = a
      rw [assemble_repr, hs]
    · intro ps hp
      have h := regular_extend F hr ps hp
      refine ⟨h, ?_⟩
      apply regular_contract jR (ps.map j.toFun) hc
      rw [List.map_map]
      exact h
