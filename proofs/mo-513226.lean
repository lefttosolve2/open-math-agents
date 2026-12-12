import OMAStatements.S_mo_513226
import Mathlib

/-!
# Exact recovery of the splitting pattern from bounded Frobenius data

Lift one candidate root at a time. Its integral evaluation is
divisible by the modulus, but smaller in absolute value. After exact
division, cancel the common monic factor even over a residue ring
with zero divisors. This preserves multiplicity information.
-/

namespace OMA.P513226
open OMA.S_mo_513226 Polynomial

lemma consLP {K : Type} [CommRing K] (x : K) (xs : List K) :
    linearProd (x::xs) = (X-C x)*linearProd xs := by simp [linearProd]

lemma permLP {K : Type} [CommRing K] {x y : List K} (h : x.Perm y) :
    linearProd x = linearProd y := (h.map (fun t => X-C t)).prod_eq

lemma castLP (l : List ℤ) :
    (linearProd l).map (Int.castRingHom ℝ) = linearProd (l.map (Int.castRingHom ℝ)) := by
  induction l with
  | nil => simp [linearProd]
  | cons x l ih => rw [List.map_cons,consLP,consLP,Polynomial.map_mul,ih,
      Polynomial.map_sub,map_X,map_C]

lemma evalBound (x : List ℝ) (t B : ℝ) (ht : |t| ≤ B) (hx : ∀ r ∈ x, |r| ≤ B) :
    |(linearProd x).eval t| ≤ (2*B)^x.length := by
  induction x with
  | nil => simp [linearProd]
  | cons r x ih =>
    obtain ⟨hr,hs⟩ := List.forall_mem_cons.mp hx
    rw [consLP,eval_mul,eval_sub,eval_X,eval_C,abs_mul,List.length_cons,pow_succ']
    apply mul_le_mul (by linarith [abs_sub t r]) (ih hs) (abs_nonneg _)
    linarith [abs_nonneg t]

lemma integralRoot {M B : ℕ} {P : ℤ[X]} {xs : List ℝ} {a : ℤ}
    (hM : (2*B)^xs.length < M) (he : P.map (Int.castRingHom ℝ) = linearProd xs)
    (hx : ∀ r ∈ xs, |r| ≤ (B:ℝ)) (ha : a.natAbs ≤ B)
    (hmod : (P.map (Int.castRingHom (ZMod M))).eval (a:ZMod M) = 0) :
    P.eval a = 0 ∧ (a:ℝ) ∈ xs := by
  have hd : (M:ℤ) ∣ P.eval a := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change (Int.castRingHom (ZMod M)) _ = _
    rw [← Polynomial.eval_map_apply]
    exact hmod
  have hr : |(a:ℝ)| ≤ B := by
    rw [← Int.cast_abs,← Nat.cast_natAbs]; exact_mod_cast ha
  have heval : ((P.eval a:ℤ):ℝ) = (linearProd xs).eval (a:ℝ) := by
    rw [← he]; exact (Polynomial.eval_map_apply (p:=P) (Int.castRingHom ℝ) a).symm
  have hlt : (P.eval a).natAbs < M := by
    have h : (2*(B:ℝ))^xs.length < (M:ℝ) := by exact_mod_cast hM
    rw [← Nat.cast_lt (α:=ℝ),Nat.cast_natAbs,Int.cast_abs,heval]
    exact (evalBound xs _ _ hr hx).trans_lt h
  have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using hlt)
  refine ⟨h0,?_⟩
  rw [h0,Int.cast_zero,eq_comm,linearProd,eval_list_prod,List.prod_eq_zero_iff,
    List.map_map,List.mem_map] at heval
  obtain ⟨x,hx',h⟩ := heval
  simp [sub_eq_zero] at h
  exact h.symm ▸ hx'
end OMA.P513226

namespace OMA.P513226

lemma deficit (x : List ℝ) (a : ℝ) : (x.map (fun r => (r-a)^2)).sum = 0 ↔
    x = List.replicate x.length a := by
  induction x with
  | nil => simp
  | cons r x ih =>
    have h : 0 ≤ (x.map (fun t => (t-a)^2)).sum := by
      apply List.sum_nonneg
      intro y hy
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      exact sq_nonneg _
    rw [List.map_cons,List.sum_cons,List.length_cons,List.replicate_succ,List.cons.injEq,← ih]
    constructor
    · intro he
      exact ⟨by nlinarith,by nlinarith [sq_nonneg (r-a)]⟩
    · rintro ⟨rfl,he⟩
      simp [he]

lemma many (p : ℕ) [Fact p.Prime] (hp : p%4=3) :
    (∑ x : ZMod p, quadraticChar (ZMod p) (x^3-x)) = 0 := by
  have hm : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare,ZMod.exists_sq_eq_neg_one_iff]
    exact not_not.mpr hp
  let f := fun x : ZMod p => quadraticChar (ZMod p) (x^3-x)
  have neg (x : ZMod p) : f (-x) = -f x := by
    unfold f
    rw [show (-x)^3-(-x) = (-1)*(x^3-x) by ring, map_mul,hm,neg_one_mul]
  have hh := Equiv.sum_comp (Equiv.neg (ZMod p)) f
  change (∑ x : ZMod p, f x) = 0
  change (∑ x : ZMod p, f (-x)) = ∑ x : ZMod p, f x at hh
  simp_rw [neg,Finset.sum_neg_distrib] at hh
  omega
end OMA.P513226

namespace OMA.P513226
open OMA.S_mo_513226 Polynomial

lemma liftList (B M : ℕ) (P : ℤ[X]) (xs : List ℝ) (ys : List ℤ)
    (hb : 1 ≤ B) (hlen : xs.length = ys.length) (hM : (2*B)^xs.length < M)
    (he : P.map (Int.castRingHom ℝ) = linearProd xs)
    (hx : ∀ r ∈ xs, |r| ≤ (B:ℝ)) (hy : ∀ t ∈ ys, t.natAbs ≤ B)
    (hm : P.map (Int.castRingHom (ZMod M)) = (linearProd ys).map (Int.castRingHom (ZMod M))) :
    xs.Perm (ys.map (Int.castRingHom ℝ)) := by
  induction ys generalizing P xs with
  | nil =>
    simp at hlen
    simp [hlen]
  | cons a ys ih =>
    obtain ⟨ha,hy'⟩ := List.forall_mem_cons.mp hy
    rw [consLP,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C] at hm
    have ha0 : (P.map (Int.castRingHom (ZMod M))).eval (a:ZMod M) = 0 := by
      rw [hm,eval_mul,eval_sub,eval_X,eval_C]
      simp
    obtain ⟨h0,hmem⟩ := integralRoot hM he hx ha ha0
    obtain ⟨Q,hQ⟩ := (dvd_iff_isRoot.mpr h0 : X - C a ∣ P)
    obtain ⟨l,t,hl⟩ := List.append_of_mem hmem
    let rs := l ++ t
    have hp : xs.Perm ((a:ℝ)::rs) := hl.symm ▸ List.perm_middle
    have hr : rs.length = ys.length := by
      rw [hp.length_eq, List.length_cons,List.length_cons] at hlen
      omega
    have hne : (2*B)^rs.length < M := by
      exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega)
        (by rw [hp.length_eq,List.length_cons]; omega)) hM
    rw [hQ,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C,permLP hp,consLP] at he
    rw [hQ,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C] at hm
    have hreal : Q.map (Int.castRingHom ℝ) = linearProd rs :=
      (monic_X_sub_C (a:ℝ)).isRegular.1 he
    have hmod := (monic_X_sub_C ((Int.castRingHom (ZMod M)) a)).isRegular.1 hm
    have hxs (r : ℝ) (h : r ∈ rs) : |r| ≤ (B:ℝ) :=
      hx _ (hp.mem_iff.mpr (List.mem_cons_of_mem _ h))
    exact hp.trans (List.Perm.cons _ (ih Q rs hr hne hreal hxs hy' hmod))

end OMA.P513226

open OMA.S_mo_513226 OMA.P513226 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_513226.main := by
  refine ⟨?_,deficit,many⟩
  intro B M P xs ys hb hlen hM he hx hy
  refine ⟨liftList B M P xs ys hb hlen hM he hx hy,?_⟩
  intro hp
  have h : P = linearProd ys := by
    apply Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
    rw [he,castLP,permLP hp]
  rw [h]
