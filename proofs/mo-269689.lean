import OMAStatements.S_mo_269689
import Mathlib

open OMA.S_mo_269689
open scoped BigOperators

namespace OMA.P_mo_269689

lemma sf {n : Nat} (f : Fin n → Int) : sumFin f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, ih, Fin.sum_univ_castSucc]

lemma pairing {d : Nat} (S : Cone d) (m v : Lat d) (q : Nat)
    (w : Fin S.numRays → Nat)
    (h : ∀ j, (q : Int) * v j = sumFin (fun i => (w i : Int) * S.rays i j)) :
    (q : Int) * dot m v = sumFin (fun i => (w i : Int) * dot m (S.rays i)) := by
  calc
    _ = ∑ j, m j * ((q : Int) * v j) := by
      rw [dot, sf, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ j, ∑ i, m j * ((w i : Int) * S.rays i j) := by
      simp_rw [h, sf, Finset.mul_sum]
    _ = ∑ i, ∑ j, (w i : Int) * (m j * S.rays i j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by simp_rw [dot, sf, Finset.mul_sum]

lemma height {d : Nat} (S : Cone d) (m v : Lat d) (hm : IsGorensteinDatum S m)
    (q : Nat) (w : Fin S.numRays → Nat)
    (h : ∀ j, (q : Int) * v j = sumFin (fun i => (w i : Int) * S.rays i j)) :
    (q : Int) * dot m v = sumFin (fun i => (w i : Int)) := by
  change ∀ i, dot m (S.rays i) = 1 at hm
  simpa [hm] using pairing S m v q w h

lemma height_pos {d : Nat} (S : Cone d) (m v : Lat d) (hm : IsGorensteinDatum S m)
    (hv : InCone S v) (hn : IsNonzero v) : 1 ≤ dot m v := by
  obtain ⟨q,w,hq,hw⟩ := hv
  obtain ⟨j,hj⟩ := hn
  have hq' : (0 : Int) < q := by exact_mod_cast hq
  have hex : ∃ i, w i ≠ 0 := by
    by_contra! hzero
    have hz : (q : Int) * v j = 0 := by simpa [hzero, sf] using hw j
    exact hj ((mul_eq_zero.mp hz).resolve_left (ne_of_gt hq'))
  obtain ⟨i,hi⟩ := hex
  have hi' : (0 : Int) < w i := by exact_mod_cast Nat.pos_of_ne_zero hi
  have hs : (w i : Int) ≤ ∑ k, (w k : Int) :=
    Finset.single_le_sum (fun k _ => Int.natCast_nonneg (w k)) (Finset.mem_univ i)
  have he := height S m v hm q w hw
  rw [sf] at he
  by_contra! hc
  have hle : (q : Int) * dot m v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hq') (by omega)
  omega

lemma raycone {d : Nat} {S : Cone d} {v : Lat d} (h : RayInCone S v) : InCone S v := by
  classical
  obtain ⟨i,hi⟩ := h
  refine ⟨1,fun k => if i = k then 1 else 0,by decide,?_⟩
  intro j
  simp [sf, apply_ite, hi]

lemma rayheight {d : Nat} {S : Cone d} {m v : Lat d}
    (hm : IsGorensteinDatum S m) (h : RayInCone S v) : dot m v = 1 := by
  obtain ⟨i,rfl⟩ := h
  exact hm i

lemma subdot {d : Nat} (a b v : Lat d) :
    dot (fun j => a j - b j) v = dot a v - dot b v := by
  simp [dot, sf, sub_mul, Finset.sum_sub_distrib]

lemma cart_sub {d : Nat} {D E : GorensteinFan d} (p : FanRefinement D E)
    (c : Fin E.numCones) (v : Lat d) :
    dot (relCanCartierDatum p c) v =
      dot (D.antiCanDatum (p.coneMap c)) v - dot (E.antiCanDatum c) v :=
  subdot _ _ _

lemma owncone {d : Nat} (D E : GorensteinFan d) (p : FanRefinement D E)
    (r : Fin E.numRays) : InCone (D.cones (p.coneMap (E.rayCone r))) (E.rayGen r) :=
  p.refines _ _ (raycone (E.rayInCone r))

lemma coeff {d : Nat} (D E : GorensteinFan d) (p : FanRefinement D E)
    (r : Fin E.numRays) (c : Fin D.numCones) (hc : InCone (D.cones c) (E.rayGen r)) :
    relCanCoeff p r = dot (D.antiCanDatum c) (E.rayGen r) - 1 := by
  unfold relCanCoeff pullbackCanCoeff
  rw [D.compatible _ _ _ (owncone D E p r) hc]
  ring

lemma cart {d : Nat} (D E : GorensteinFan d) (p : FanRefinement D E)
    (c : Fin E.numCones) (r : Fin E.numRays) (h : RayInCone (E.cones c) (E.rayGen r)) :
    dot (relCanCartierDatum p c) (E.rayGen r) = relCanCoeff p r := by
  rw [cart_sub, rayheight (E.gorenstein c) h,
    coeff D E p r (p.coneMap c) (p.refines _ _ (raycone h))]

lemma cart_nonneg {d : Nat} (D E : GorensteinFan d) (p : FanRefinement D E)
    (c : Fin E.numCones) (v : Lat d) (hv : InCone (E.cones c) v) :
    0 ≤ dot (relCanCartierDatum p c) v := by
  obtain ⟨q,w,hq,hw⟩ := hv
  have hq' : (0 : Int) < q := by exact_mod_cast hq
  have hh (i : Fin (E.cones c).numRays) : 0 ≤ dot (relCanCartierDatum p c) ((E.cones c).rays i) := by
    have hr : RayInCone (E.cones c) ((E.cones c).rays i) := ⟨i,rfl⟩
    have hn : IsNonzero ((E.cones c).rays i) := by
      by_contra! hz
      have hz' (j : Fin d) : (E.cones c).rays i j = 0 := by
        by_contra h
        exact hz ⟨j,h⟩
      have he := E.gorenstein c i
      simp [dot, sf, hz'] at he
    have hp := height_pos _ _ _ (D.gorenstein (p.coneMap c)) (p.refines _ _ (raycone hr)) hn
    rw [cart_sub, E.gorenstein c i]
    omega
  have he := pairing (E.cones c) (relCanCartierDatum p c) v q w hw
  rw [sf] at he
  have hs := Finset.sum_nonneg (s := Finset.univ) (fun i _ => mul_nonneg (Int.natCast_nonneg (w i)) (hh i))
  by_contra! hz
  have ht := mul_neg_of_pos_of_neg hq' hz
  omega

end OMA.P_mo_269689

open OMA.P_mo_269689

theorem OMA.solution : type_of% @OMA.S_mo_269689.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro d D E p r c hc
    have he := coeff D E p r c hc
    refine ⟨he,?_,?_⟩
    · intro q w hq hw
      have hh := height _ _ _ (D.gorenstein c) q w hw
      rw [he]
      constructor <;> linarith
    · intro hw
      have hh := height _ _ _ (D.gorenstein c) 1 (fun _ => 1) (by simpa using hw)
      rw [he]
      simpa [sf] using congrArg (fun x : Int => x - 1) hh
  · intro d D E p
    refine ⟨?_,?_,?_,?_⟩
    · intro r s he
      have hc : InCone (D.cones (D.rayCone s)) (E.rayGen r) := he ▸ raycone (D.rayInCone s)
      rw [coeff D E p r _ hc, he, rayheight (D.gorenstein _) (D.rayInCone s)]
      norm_num
    · intro r
      rw [coeff D E p r _ (owncone D E p r)]
      have hh := height_pos _ _ _ (D.gorenstein _) (owncone D E p r) (E.rayNonzero r)
      omega
    · exact cart D E p
    · intro c c' v h h'
      simp only [cart_sub]
      rw [D.compatible _ _ _ (p.refines _ _ h) (p.refines _ _ h'), E.compatible _ _ _ h h']
  · intro d D E p r c hc
    have he := coeff D E p r c hc
    constructor
    · rw [he]; omega
    · constructor
      · intro hz
        obtain ⟨q,w,hq,hw⟩ := hc
        refine ⟨q,w,hq,?_,hw⟩
        have hh := height _ _ _ (D.gorenstein c) q w hw
        have hd : dot (D.antiCanDatum c) (E.rayGen r) = 1 := by omega
        simpa [hd] using hh
      · rintro ⟨q,w,hq,hs,hw⟩
        have hh := height _ _ _ (D.gorenstein c) q w hw
        have hq' : (0 : Int) < q := by exact_mod_cast hq
        rw [← hs] at hh
        rw [he]
        nlinarith
  · intro d D E F p t r
    have he : relCanCoeff (p.comp t) r =
        relCanCoeff t r + dot (relCanCartierDatum p (t.coneMap (F.rayCone r))) (F.rayGen r) := by
      simp only [relCanCoeff, pullbackCanCoeff, FanRefinement.comp, cart_sub]
      ring
    refine ⟨he,?_,?_⟩
    · rw [he]
      have hh := cart_nonneg D E p _ _ (owncone E F t r)
      omega
    · intro c q w idx hq hi hw
      have hc : InCone (E.cones c) (F.rayGen r) := ⟨q,w,hq,hw⟩
      have ht := E.compatible _ _ _ (owncone E F t r) hc
      have hp := D.compatible _ _ _ (p.refines _ _ (owncone E F t r)) (p.refines _ _ hc)
      have hd : dot (relCanCartierDatum p (t.coneMap (F.rayCone r))) (F.rayGen r) =
          dot (relCanCartierDatum p c) (F.rayGen r) := by
        simp only [cart_sub]; rw [ht,hp]
      rw [he, hd, mul_add, pairing (E.cones c) _ _ q w hw]
      congr 1
      apply congrArg sumFin
      funext i
      have hr : RayInCone (E.cones c) (E.rayGen (idx i)) := ⟨i,(hi i).symm⟩
      rw [← hi i, cart D E p c (idx i) hr]
