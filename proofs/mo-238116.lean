import OMAStatements.S_mo_238116
import Mathlib

-- Problem: mo-238116
-- Upstream: https://mathoverflow.net/questions/238116
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_238116
namespace OMA.Aux_mo_238116
variable {R : Type} (S : StarRingData R)

abbrev ringOf : Ring R :=
  letI : Add R := ⟨S.add⟩
  letI : Mul R := ⟨S.mul⟩
  letI : Neg R := ⟨S.neg⟩
  letI : Zero R := ⟨S.zero⟩
  letI : One R := ⟨S.one⟩
  Ring.ofMinimalAxioms S.add_assoc S.zero_add
    (fun a => (S.add_comm _ a).trans (S.add_neg a))
    S.mul_assoc S.one_mul S.mul_one S.left_distrib S.right_distrib

lemma sz : S.star S.zero = S.zero := by
  let _ := ringOf S
  have h := S.star_add S.zero S.zero
  rw [S.zero_add] at h
  exact (left_eq_add.mp (show S.star S.zero = S.star S.zero + S.star S.zero from h))

lemma so : S.star S.one = S.one := by
  have h := S.star_mul (S.star S.one) S.one
  rwa [S.mul_one, S.star_invol, S.mul_one, eq_comm] at h

lemma sn (x : R) : S.star (S.neg x) = S.neg (S.star x) := by
  let _ := ringOf S
  apply eq_neg_of_add_eq_zero_right
  change S.add (S.star x) (S.star (S.neg x)) = S.zero
  rw [← S.star_add, S.add_neg, sz]

lemma products [Ring R] (a b : R) (ha : a*a=a) (hb : b*b=b) :
    let z := 1 + (a + -b)*(b + -a)
    a*z = a*b*a ∧ z*a = a*b*a := by
  dsimp
  constructor
  · simp only [mul_one, mul_add, add_mul, neg_mul, mul_neg, ← mul_assoc, ha,
      show a*b*b=a*b by rw [mul_assoc, hb]]
    abel
  · simp only [one_mul, mul_add, add_mul, neg_mul, mul_neg, mul_assoc, ha,
      show b*(b*a)=b*a by rw [← mul_assoc, hb]]
    abel

lemma similar [Ring R] (e p : R) (he : e*e=e) (hp : p*p=p)
    (ep : e*p=p) (pe : p*e=e) :
    let u := 1 + -e + p
    let v := 1 + -p + e
    u*v=1 ∧ v*u=1 ∧ v*e*u=p := by
  dsimp
  have h : (1 + -p + e)*e=e := by rw [add_mul, add_mul, one_mul, neg_mul, pe, he]; abel
  rw [h]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [mul_add, add_mul, neg_mul, mul_neg, one_mul, mul_one, ep, pe, he, hp] <;> abel

end OMA.Aux_mo_238116
open OMA.Aux_mo_238116

theorem OMA.solution : type_of% @OMA.S_mo_238116.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R S e i he hi ih z p u v
    unfold IsIdemp at he
    let _ := ringOf S
    have hs : S.star z = z := by
      unfold z kaplanskyZ
      rw [S.star_add, so, S.star_mul, S.star_add, S.star_add, sn, sn, S.star_invol]
    have ht : S.mul (S.star e) (S.star e) = S.star e := by rw [← S.star_mul, he]
    have h : S.mul e z = S.mul (S.mul e (S.star e)) e ∧
        S.mul z e = S.mul (S.mul e (S.star e)) e := products e (S.star e) he ht
    have ec := h.1.trans h.2.symm
    change S.mul z i = S.one at hi
    change S.mul i z = S.one at ih
    have pz : S.mul p z = S.mul e (S.star e) := by
      unfold p
      rw [S.mul_assoc, ih, S.mul_one]
    have ep : S.mul e p = p := by
      unfold p
      rw [← S.mul_assoc, ← S.mul_assoc, he]
    have pe : S.mul p e = e := by
      calc
        _ = S.mul (S.mul p (S.mul e z)) i := by
          rw [S.mul_assoc p, S.mul_assoc e, hi, S.mul_one]
        _ = e := by rw [ec, ← S.mul_assoc, pz, ← h.1, S.mul_assoc, hi, S.mul_one]
    have zp : S.mul z p = S.mul e (S.star e) := by
      have c : S.mul (S.star e) z = S.mul z (S.star e) := by
        have t := congrArg S.star ec
        rwa [S.star_mul, S.star_mul, hs, eq_comm] at t
      unfold p
      rw [← S.mul_assoc, ← S.mul_assoc, ← ec, S.mul_assoc e z, ← c,
        S.mul_assoc, S.mul_assoc, hi, S.mul_one]
    have ps : S.star p = p := by
      have t := congrArg S.star zp
      rw [S.star_mul z p, S.star_mul e (S.star e), hs, S.star_invol, ← pz] at t
      have w := congrArg (fun a => S.mul a i) t
      simpa only [S.mul_assoc, hi, S.mul_one] using w
    have pp : S.mul p p = p := by
      calc
        _ = S.mul p (S.mul e p) := by rw [ep]
        _ = p := by rw [← S.mul_assoc, pe, ep]
    exact ⟨hs, ec, ⟨ps, pp⟩, ep, pe, ⟨p, e, pe, ep⟩, similar e p he pp ep pe⟩
  · intro R S
    refine ⟨?_, ?_, ?_⟩
    · intro e f he hf
      unfold IsIdemp at he hf
      constructor
      · rintro ⟨a,b,fa,eb,at',bt,ba,ab⟩
        refine ⟨b f, a e, ?_, ?_⟩
        · rw [← bt, fa, ba e he]
        · rw [← at', eb, ab f hf]
      · rintro ⟨x,y,xy,yx⟩
        have fy : S.mul f y = S.mul y e := by rw [← yx, S.mul_assoc, xy]
        have ex : S.mul e x = S.mul x f := by rw [← xy, S.mul_assoc, yx]
        refine ⟨S.mul (S.mul f y), S.mul (S.mul e x), ?_, ?_,
          fun r t => (S.mul_assoc _ r t).symm, fun r t => (S.mul_assoc _ r t).symm, ?_, ?_⟩
        · intro r
          rw [← S.mul_assoc, ← S.mul_assoc, hf]
        · intro r
          rw [← S.mul_assoc, ← S.mul_assoc, he]
        · intro r hr
          rw [fy, S.mul_assoc y, hr, S.mul_assoc e, ← S.mul_assoc x, xy, hr, hr]
        · intro r hr
          rw [ex, S.mul_assoc x, hr, S.mul_assoc f, ← S.mul_assoc y, yx, hr, hr]
    · rintro p q _ _ ⟨v,h,k⟩
      exact ⟨S.star v,v,h,k⟩
    · intro p q x y b _ hq _ yx px xq sb _ _ c d
      let a := S.mul b x
      have aa : S.mul a (S.star a) = p := by
        unfold a
        rw [S.star_mul, sb, S.mul_assoc, ← S.mul_assoc x, ← c, ← S.mul_assoc, d]
      have aq : S.mul a q = a := by unfold a; rw [S.mul_assoc, xq]
      have qa : S.mul q (S.star a) = S.star a := by
        have t := congrArg S.star aq
        rwa [S.star_mul, hq.1] at t
      have ax : S.mul a (S.star x) = S.mul (S.mul x (S.star x)) b := by
        unfold a
        rw [S.mul_assoc, c]
      have xa : S.mul x (S.star a) = S.mul a (S.star x) := by
        rw [ax, show S.star a = S.mul (S.star x) b by unfold a; rw [S.star_mul, sb],
          S.mul_assoc]
      have t : S.mul x (S.mul (S.star a) a) = x := by
        rw [← S.mul_assoc, xa]
        unfold a
        rw [S.mul_assoc b x (S.star x), ← S.mul_assoc, S.mul_assoc b (S.mul x (S.star x)), ← c, ← S.mul_assoc, d, px]
      refine ⟨S.star a, by rw [S.star_invol, aa], ?_⟩
      rw [S.star_invol]
      have w := congrArg (S.mul y) t
      rwa [← S.mul_assoc, yx, ← S.mul_assoc, qa] at w
  · intro R S
    let _ := ringOf S
    have mz : ∀ a, S.mul a S.zero = S.zero := fun a => mul_zero a
    have zm : ∀ a, S.mul S.zero a = S.zero := fun a => zero_mul a
    have az : ∀ a, S.add a S.zero = a := fun a => add_zero a
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      exact ⟨p, by rw [hp.1, hp.2], by rw [hp.1, hp.2]⟩
    · rintro p q ⟨a,h,k⟩
      exact ⟨S.star a, by rw [S.star_invol, k], by rw [S.star_invol, h]⟩
    · rintro p q r hp _ hr ⟨a,h,k⟩ ⟨b,l,m⟩
      refine ⟨S.mul b a, ?_, ?_⟩
      · rw [S.star_mul, S.mul_assoc, ← S.mul_assoc (S.star b), l, ← k,
          S.mul_assoc a, h, ← S.mul_assoc, h, hp.2]
      · rw [S.star_mul, S.mul_assoc, ← S.mul_assoc a, k, ← l,
          S.mul_assoc (S.star b), m, ← S.mul_assoc, m, hr.2]
    · intro p q hp hq
      simp [IsProj, mat2StarRing, diag2, sz, mz, zm, az, S.zero_add, hp.1, hp.2, hq.1, hq.2]
    · rintro _ _ _ _ ⟨a,h,k⟩ ⟨b,l,m⟩
      exact ⟨diag2 S a b, by simp [mat2StarRing, diag2, sz, mz, zm, az, S.zero_add, h, l],
        by simp [mat2StarRing, diag2, sz, mz, zm, az, S.zero_add, k, m]⟩
    · simp [IsUnitary, mat2StarRing, swapMat2, sz, so, mz, zm, az, S.zero_add, S.one_mul]
    · intro p q
      constructor
      · simp [mat2StarRing, swapMat2, diag2, sz, so, mz, zm, az, S.zero_add, S.one_mul, S.mul_one]
      · intro hp hq
        refine ⟨⟨S.zero,q,p,S.zero⟩, ?_, ?_⟩ <;>
          simp [mat2StarRing, diag2, sz, mz, zm, az, S.zero_add, hp.1, hp.2, hq.1, hq.2]
  · intro K R half hh hn M e p i
    let _ := ringOf (commStarRing R)
    have mz : ∀ a, R.mul a R.zero = R.zero := fun a => mul_zero a
    have zm : ∀ a, R.mul R.zero a = R.zero := fun a => zero_mul a
    have az : ∀ a, R.add a R.zero = a := fun a => add_zero a
    have nz : R.neg R.zero = R.zero := neg_zero
    have nn : R.mul (R.neg R.one) (R.neg R.one) = R.one :=
      (neg_mul_neg (1 : K) 1).trans (one_mul _)
    have mo : ∀ a, R.mul a R.one = a := fun a => mul_one a
    have hh' := (R.mul_comm _ _).trans hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, p, e, ?_, ?_⟩ <;>
      simp [IsIdemp, IsProj, M, e, p, i, kaplanskyZ, mat2StarRing, commStarRing,
        mz, zm, az, nz, nn, mo, R.zero_add, R.add_neg, hh, hh', hn, Ne.symm hn]
