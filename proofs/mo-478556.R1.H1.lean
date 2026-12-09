import OMAReductions.R_mo_478556_R1

/-!
For the nonexceptional residue classes, the classical constructions give
infinitely many four-cube representations. This proof uses Demjanenko's
families and Watkins's Pell construction, with finite seed checks and a
separate prime-divisor construction for multiples of six.

* V. A. Demjanenko (1966):
  https://www.mathnet.ru/eng/ivm2756
* M. Watkins, On Demjanenko's Work on Sums of Four Cubes:
  https://magma.maths.usyd.edu.au/~watkins/papers/fourcubes.pdf

The first merged reduction by @mariebks supplies the Pell seed theorem.
-/

namespace FourCubeRepresentations

open OMA.R_mo_478556_R1

def Reps (k : ℤ) : Set (Fin 4 → ℤ) := {x | ∑ i, x i ^ 3 = k}

theorem of_two_cubes (a b : ℤ) : (Reps (a^3+b^3)).Infinite := by
  let f (t : ℤ) : Fin 4 → ℤ := ![a,b,t,-t]
  have hi : Function.Injective f := fun _ _ h => congrFun h 2
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨t,rfl⟩
  unfold Reps
  change ∑ i, (f t i)^3 = a^3+b^3
  simp only [Fin.sum_univ_four]
  change a^3+b^3+t^3+(-t)^3 = a^3+b^3
  ring

theorem of_neg {k : ℤ} (h : (Reps k).Infinite) : (Reps (-k)).Infinite := by
  apply (h.image (f := fun x => -x) neg_injective.injOn).mono
  rintro _ ⟨x, hx, rfl⟩
  change (∑ i, (-x i)^3) = -k
  simp only [show ∀ z : ℤ, (-z)^3 = -(z^3) by intro; ring, Finset.sum_neg_distrib]
  exact congrArg Neg.neg hx

private theorem nonsquare_between {s n : ℤ} (hs : 0 ≤ s)
    (hl : s^2 < n) (hu : n < (s+1)^2) : ¬ IsSquare n := by
  rintro ⟨x,rfl⟩
  have hx : x*x = |x| ^ 2 := by rw [sq_abs,pow_two]
  by_cases h : |x| ≤ s
  · have hh := mul_self_le_mul_self (abs_nonneg x) h
    nlinarith
  · have hh := mul_self_le_mul_self (by omega : 0 ≤ s+1) (by omega : s+1 ≤ |x|)
    nlinarith

theorem of_nonsquare_product (a b c d : ℤ) (hD : 0 < -(a+b)*(c+d))
    (hns : ¬ IsSquare (-(a+b)*(c+d))) (hgap : a ≠ b ∨ c ≠ d) :
    (Reps (a^3+b^3+c^3+d^3)).Infinite := by
  have haux {w x y z : ℤ} (hu : 0 < w+x) (hv : y+z < 0)
      (hn : ¬ IsSquare (-(w+x)*(y+z))) (hg : w ≠ x ∨ y ≠ z) :
      (Reps (w^3+x^3+y^3+z^3)).Infinite := by
    rcases le_total x w with hwx | hwx <;> rcases le_total z y with hyz | hyz
    · exact pell_seed w x y z _ rfl hu hv hwx hyz (by omega) hn
    · apply pell_seed w x z y _ (by ring) hu (by omega) hwx hyz (by omega)
      simpa only [show -(w+x)*(z+y) = -(w+x)*(y+z) by ring] using hn
    · apply pell_seed x w y z _ (by ring) (by omega) hv hwx hyz (by omega)
      simpa only [show -(x+w)*(y+z) = -(w+x)*(y+z) by ring] using hn
    · apply pell_seed x w z y _ (by ring) (by omega) (by omega) hwx hyz (by omega)
      simpa only [show -(x+w)*(z+y) = -(w+x)*(y+z) by ring] using hn
  rcases mul_pos_iff.mp hD with ⟨hab,hcd⟩ | ⟨hab,hcd⟩
  · have h := haux (w := c) (x := d) (y := a) (z := b) hcd (by omega) (by
      simpa only [show -(c+d)*(a+b) = -(a+b)*(c+d) by ring] using hns) (hgap.elim Or.inr Or.inl)
    simpa only [show c^3+d^3+a^3+b^3=a^3+b^3+c^3+d^3 by ring] using h
  · exact haux (w := a) (x := b) (y := c) (z := d) (by omega) hcd hns hgap

theorem of_square_gap (a b c d s : ℤ) (hs : 0 ≤ s)
    (hl : s^2 < -(a+b)*(c+d)) (hu : -(a+b)*(c+d) < (s+1)^2)
    (hgap : a ≠ b ∨ c ≠ d) : (Reps (a^3+b^3+c^3+d^3)).Infinite :=
  of_nonsquare_product a b c d ((sq_nonneg s).trans_lt hl)
    (nonsquare_between hs hl hu) hgap

theorem of_cancel_pair (a b c d : ℤ) (h : a + b = 0 ∨ c + d = 0) :
    (Reps (a^3+b^3+c^3+d^3)).Infinite := by
  rcases h with h | h
  · have hz : b = -a := by omega
    rw [hz, show a^3+(-a)^3+c^3+d^3 = c^3+d^3 by ring]
    exact of_two_cubes c d
  · have hz : d = -c := by omega
    rw [hz, show a^3+b^3+c^3+(-c)^3 = a^3+b^3 by ring]
    exact of_two_cubes a b

end FourCubeRepresentations

namespace FourCubeRepresentations

private theorem factor_properties {m q : ℕ} (hp : q.Prime) (hd : q ∣ 24*m+13) :
    5 ≤ q ∧ q % 2 = 1 ∧ q % 3 ≠ 0 := by
  have htwo : ¬ 2 ∣ q := by
    intro h
    have hh := Nat.dvd_iff_mod_eq_zero.mp (h.trans hd)
    omega
  have hthree : ¬ 3 ∣ q := by
    intro h
    have hh := Nat.dvd_iff_mod_eq_zero.mp (h.trans hd)
    omega
  refine ⟨?_, by have hh := Nat.dvd_iff_mod_eq_zero.not.mp htwo; omega,
    Nat.dvd_iff_mod_eq_zero.not.mp hthree⟩
  have hq := hp.two_le
  by_contra! h
  interval_cases q <;> simp_all

private theorem square_mod_twentyfour {q : ℤ} (hodd : q % 2 = 1) (hthree : q % 3 ≠ 0) :
    q^2 ≡ 1 [ZMOD 24] := by
  let r : Fin 24 := ⟨(q % 24).toNat, by omega⟩
  have hr : (r.val : ℤ) = q % 24 := by dsimp [r]; omega
  have finite : ∀ r : Fin 24, (r.val : ℤ) % 2 = 1 → (r.val : ℤ) % 3 ≠ 0 →
      (r.val : ℤ)^2 ≡ 1 [ZMOD 24] := by decide
  have hf := finite r (by rw [hr]; omega) (by rw [hr]; omega)
  rw [hr] at hf
  exact ((Int.mod_modEq q 24).symm.pow 2).trans hf

private theorem far_factor (m : ℕ) : ∃ q : ℕ, q.Prime ∧ q ∣ 24*m+13 ∧
    3*(q : ℤ)^4 ≤ |(24*(m : ℤ)+13)-(q : ℤ)^6| := by
  let N := 24*m+13
  obtain ⟨q,hpq,hdq⟩ := Nat.exists_prime_and_dvd (n := N) (by dsimp [N]; omega)
  have from_two {p r : ℕ} (hpp : p.Prime) (hpr : r.Prime) (hdp : p ∣ N) (hdr : r ∣ N)
      (hpr' : p < r) : 3*(p : ℤ)^4 ≤ |(N : ℤ)-(p : ℤ)^6| ∨
        3*(r : ℤ)^4 ≤ |(N : ℤ)-(r : ℤ)^6| := by
    obtain ⟨hp5,hpo,_⟩ := factor_properties hpp hdp
    obtain ⟨hr5,hro,_⟩ := factor_properties hpr hdr
    have hp0 : (0 : ℤ) ≤ p := by positivity
    have hpr2 : (p : ℤ)+2 ≤ r := by omega
    have hr5' : (5 : ℤ) ≤ r := by exact_mod_cast hr5
    have hm5 := pow_le_pow_left₀ hp0 (show (p : ℤ) ≤ r by omega) 5
    have hm4 := pow_le_pow_left₀ hp0 (show (p : ℤ) ≤ r by omega) 4
    have hg1 := mul_le_mul_of_nonneg_left hm5 hp0
    have hg2 := mul_le_mul_of_nonneg_right hpr2 (show 0 ≤ (r : ℤ)^5 by positivity)
    have hg3 := mul_pos (show (0 : ℤ) < 2*(r : ℤ)-6 by omega)
      (show 0 < (r : ℤ)^4 by positivity)
    by_contra! h
    have hpbound := (abs_lt.mp h.1).2
    have hrbound := (abs_lt.mp h.2).1
    nlinarith only [hg1,hg2,hg3,hm4,hpbound,hrbound]
  by_cases hs : ∃ r : ℕ, r.Prime ∧ r ∣ N ∧ r ≠ q
  · obtain ⟨r,hpr,hdr,hrq⟩ := hs
    have lift {p : ℕ} (h : 3*(p : ℤ)^4 ≤ |(N : ℤ)-(p : ℤ)^6|) :
        3*(p : ℤ)^4 ≤ |(24*(m : ℤ)+13)-(p : ℤ)^6| := by exact_mod_cast h
    rcases lt_or_gt_of_ne hrq with h | h
    · exact (from_two hpr hpq hdr hdq h).elim
        (fun h => ⟨r,hpr,hdr,lift h⟩) (fun h => ⟨q,hpq,hdq,lift h⟩)
    · exact (from_two hpq hpr hdq hdr h).elim
        (fun h => ⟨q,hpq,hdq,lift h⟩) (fun h => ⟨r,hpr,hdr,lift h⟩)
  · obtain ⟨hq5, hqo, hq3⟩ := factor_properties hpq hdq
    have hq5' : (5 : ℤ) ≤ q := by exact_mod_cast hq5
    have hsquare := square_mod_twentyfour (q := q) (by exact_mod_cast hqo)
      (by exact_mod_cast hq3)
    have hqmem : q ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hpq,hdq,by dsimp [N]; omega⟩
    have hsingle : N.primeFactors = {q} := by
      ext r
      simp only [Finset.mem_singleton]
      constructor
      · intro hr
        by_contra h
        exact hs ⟨r,(Nat.mem_primeFactors.mp hr).1,(Nat.mem_primeFactors.mp hr).2.1,h⟩
      · rintro rfl
        exact hqmem
    let e := N.factorization q
    have hf : N = q^e := by
      have h := Nat.prod_primeFactors_pow_factorization (n := N) (by dsimp [N]; omega)
      rw [hsingle,Finset.prod_singleton] at h
      exact h
    have hf' : 24*(m : ℤ)+13 = (q : ℤ)^e := by exact_mod_cast hf
    have he6 : e ≠ 6 := by
      intro h
      rw [h] at hf'
      have hmod : (q : ℤ)^6 ≡ 1 [ZMOD 24] := by
        convert hsquare.pow 3 using 1 <;> ring
      rw [← hf'] at hmod
      have hm := hmod.eq
      omega
    refine ⟨q,hpq,hdq,?_⟩
    rw [hf']
    rcases lt_or_gt_of_ne he6 with he | he
    · have he5 : e ≤ 5 := by omega
      have hp := pow_le_pow_right₀ (show (1 : ℤ) ≤ q by omega) he5
      have hg := mul_nonneg (show 0 ≤ (q : ℤ)^2-(q : ℤ)-3 by
        nlinarith only [hq5', sq_nonneg ((q : ℤ)-5)]) (show 0 ≤ (q : ℤ)^4 by positivity)
      have ha := neg_le_abs ((q : ℤ)^e-(q : ℤ)^6)
      nlinarith only [hp,hg,ha]
    · have he7 : 7 ≤ e := by omega
      have hp := pow_le_pow_right₀ (show (1 : ℤ) ≤ q by omega) he7
      have hg := mul_nonneg (show 0 ≤ (q : ℤ)^3-(q : ℤ)^2-3 by
        have h := mul_nonneg (show 0 ≤ (q : ℤ)-5 by omega)
          (show 0 ≤ (q : ℤ)^2 by positivity)
        nlinarith only [h,hq5',sq_nonneg ((q : ℤ)-5)]) (show 0 ≤ (q : ℤ)^4 by positivity)
      have ha := le_abs_self ((q : ℤ)^e-(q : ℤ)^6)
      nlinarith only [hp,hg,ha]

theorem multiples_six (m : ℕ) : (Reps (6*(m : ℤ))).Infinite := by
  obtain ⟨p,hpp,hd,hdist⟩ := far_factor m
  obtain ⟨hp5,hpo,hp3⟩ := factor_properties hpp hd
  obtain ⟨w,hw⟩ := hd
  let q : ℤ := p
  have hq5 : 5 ≤ q := by dsimp [q]; exact_mod_cast hp5
  have hqodd : q % 2 = 1 := by dsimp [q]; exact_mod_cast hpo
  have hq3 : q % 3 ≠ 0 := by dsimp [q]; exact_mod_cast hp3
  have hsquare := square_mod_twentyfour hqodd hq3
  have hw' : 24*(m : ℤ)+13 = q*(w : ℤ) := by dsimp [q]; exact_mod_cast hw
  have hN : q*(w : ℤ) ≡ 13 [ZMOD 24] := by rw [← hw']; show _ % _ = _ % _; omega
  have hwmod : (w : ℤ) ≡ 13*q [ZMOD 24] := by
    have hh : (w : ℤ) ≡ q*(q*(w : ℤ)) [ZMOD 24] := by
      convert (hsquare.mul (Int.ModEq.refl (w : ℤ))).symm using 1 <;> ring
    simpa only [mul_comm q 13] using hh.trans (hN.mul_left q)
  have hfiv : q^5 ≡ q [ZMOD 24] := by
    convert (hsquare.pow 2).mul (Int.ModEq.refl q) using 1 <;> ring
  have h12 : 13*q ≡ q+12 [ZMOD 24] := by
    obtain ⟨h,hh⟩ : ∃ h : ℤ, q = 2*h+1 := ⟨q/2,by omega⟩
    rw [Int.modEq_iff_dvd]
    exact ⟨-h,by rw [hh]; ring⟩
  obtain ⟨t,ht⟩ := Int.modEq_iff_add_fac.mp
    ((hfiv.add_right 12).trans (h12.symm.trans hwmod.symm))
  obtain ⟨h,hh⟩ : ∃ h : ℤ, q = 2*h+1 := ⟨q/2,by omega⟩
  let H := 2*h^2+2*h
  let a := t+H+1
  let b := -t+H
  let c := q*t+h-1
  let d := -q*t-h
  let s := (q+1)*t+h
  have hH : 2*H = q^2-1 := by dsimp [H]; rw [hh]; ring
  have hrep : a^3+c^3+b^3+d^3 = 6*(m : ℤ) := by
    have hid : 4*(a^3+c^3+b^3+d^3) = 24*q*t+q^6+12*q-13 := by
      dsimp [a,b,c,d,H]
      rw [hh]
      ring
    have heq : q*(w : ℤ) = q^6+12*q+24*q*t := by rw [ht]; ring
    linarith only [hid,heq,hw']
  have hpair : -(a+c)*(b+d) = s^2-H^2 := by dsimp [a,b,c,d,s]; ring
  have hlinear : 24*s = (q+1)*((w : ℤ)-q^5)-24 := by
    rw [ht]
    dsimp [s]
    rw [hh]
    ring
  have hdiff : 3*q^3 ≤ |(w : ℤ)-q^5| := by
    change 3*q^4 ≤ |(24*(m : ℤ)+13)-q^6| at hdist
    rw [hw',show q*(w : ℤ)-q^6=q*((w : ℤ)-q^5) by ring,abs_mul,
      abs_of_nonneg (by omega : 0 ≤ q)] at hdist
    apply le_of_mul_le_mul_left _ (by omega : 0 < q)
    linarith only [hdist,show q*(3*q^3)=3*q^4 by ring]
  have hprod := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ q+1 by omega)
  have habs : (q+1)*|(w : ℤ)-q^5| ≤ 24*|s|+24 := by
    have h := abs_add_le (24*s) (24 : ℤ)
    rw [show 24*s+24=(q+1)*((w : ℤ)-q^5) by linarith only [hlinear],
      abs_mul (q+1),abs_mul (24 : ℤ),abs_of_nonneg (by omega : 0 ≤ q+1)] at h
    norm_num at h ⊢
    exact h
  have hmargin : 12*H^2 < 3*(q+1)*q^3-36 := by
    have hpow : 12*H^2 = 3*(q^2-1)^2 := by
      rw [show 12*H^2=3*(2*H)^2 by ring,hH]
    have hq2 : (25 : ℤ) ≤ q^2 := by
      simpa [pow_two] using mul_self_le_mul_self (by norm_num : (0 : ℤ) ≤ 5) hq5
    have hq3 : 0 ≤ q^3 := pow_nonneg (by omega) _
    nlinarith only [hpow,hq2,hq3]
  have hgap : 12*H^2 < 24*|s|-12 := by linarith only [hprod,habs,hmargin]
  have hs : 0 ≤ |s|-1 := by nlinarith only [hgap,sq_nonneg H]
  have hsquare' : s^2=|s|^2 := (sq_abs s).symm
  have hpositive : 0 < H := by
    have hq2 : (25 : ℤ) ≤ q^2 := by
      simpa [pow_two] using mul_self_le_mul_self (by norm_num : (0 : ℤ) ≤ 5) hq5
    linarith only [hq2,hH]
  have hne : a ≠ c ∨ b ≠ d := by
    by_contra! h
    have hab : a+b=q^2 := by dsimp [a,b]; linarith only [hH]
    have hcd : c+d= -1 := by dsimp [c,d]; ring
    linarith only [h.1,h.2,hab,hcd,sq_nonneg q]
  rw [← hrep]
  apply of_square_gap a c b d (|s|-1) hs _ _ hne
  · rw [hpair]
    nlinarith only [hgap,hsquare']
  · rw [hpair]
    nlinarith only [hsquare',sq_pos_of_pos hpositive]

end FourCubeRepresentations

namespace FourCubeRepresentations

private structure RootTuple where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

private def RootTuple.cubes (z : RootTuple) : ℤ := z.a^3 + z.b^3 + z.c^3 + z.d^3

private def RootTuple.discriminant (z : RootTuple) : ℤ := -(z.a+z.b)*(z.c+z.d)

private def RootTuple.pairing (z : RootTuple) (i : Fin 3) : RootTuple :=
  if i.val = 0 then z else if i.val = 1 then ⟨z.a,z.c,z.b,z.d⟩ else ⟨z.a,z.d,z.b,z.c⟩

private def RootTuple.certified (z : RootTuple) (k : ℤ) : Prop :=
  z.cubes = k ∧
    ((z.a + z.b = 0 ∨ z.c + z.d = 0) ∨
      let s := z.discriminant.sqrt
      0 ≤ s ∧ s^2 < z.discriminant ∧ z.discriminant < (s+1)^2 ∧
        (z.a ≠ z.b ∨ z.c ≠ z.d))

private instance (z : RootTuple) (k : ℤ) : Decidable (z.certified k) := by
  unfold RootTuple.certified
  infer_instance

private theorem RootTuple.infinite {z : RootTuple} {k : ℤ} (h : z.certified k) :
    (Reps k).Infinite := by
  rcases h with ⟨heq, h | ⟨hs,hlo,hhi,hne⟩⟩
  · rw [← heq]
    exact of_cancel_pair _ _ _ _ h
  · rw [← heq]
    exact of_square_gap _ _ _ _ _ hs hlo hhi hne


private def middle_18t1 (t : ℤ) : RootTuple :=
  if t = -9 then ⟨-6, -2, -1, 4⟩ else
  if t = -8 then ⟨-5, -3, 1, 2⟩ else
  ⟨2 * t + 14, -2 * t - 23, -3 * t - 26, 3 * t + 30⟩

set_option maxRecDepth 4096 in
theorem progression_18t1 (t : ℤ) : (Reps (18 * t + 1)).Infinite := by
  by_cases hpos : 0 ≤ t
  · let y := t
    have hy : 0 ≤ y := by dsimp [y]; omega
    let a := 2 * t + 14
    let b := -3 * t - 26
    let c := -2 * t - 23
    let d := 3 * t + 30
    let s := t + 9
    rw [← show a^3+b^3+c^3+d^3 = 18 * t + 1 by dsimp [a,b,c,d]; ring]
    apply of_square_gap a b c d s
    · rw [show s = y + 9 by dsimp [s,y]; try ring]
      positivity
    · apply sub_pos.mp
      rw [show -(a+b)*(c+d)-s^2 = y + 3 by
        dsimp [a,b,c,d,s,y]; ring]
      positivity
    · apply sub_pos.mp
      rw [show (s+1)^2-(-(a+b)*(c+d)) = y + 16 by
        dsimp [a,b,c,d,s,y]; ring]
      positivity
    · apply Or.inl
      have h : 0 < a-b := by
        rw [show a-b = 5 * y + 40 by dsimp [a,b,y]; ring]
        positivity
      omega
  · by_cases hneg : t ≤ -11
    · let y := -t - 11
      have hy : 0 ≤ y := by dsimp [y]; omega
      let a := 2 * t + 14
      let b := 3 * t + 30
      let c := -2 * t - 23
      let d := -3 * t - 26
      let s := -5 * t - 47
      rw [← show a^3+b^3+c^3+d^3 = 18 * t + 1 by dsimp [a,b,c,d]; ring]
      apply of_square_gap a b c d s
      · rw [show s = 5 * y + 8 by dsimp [s,y]; try ring]
        positivity
      · apply sub_pos.mp
        rw [show -(a+b)*(c+d)-s^2 = 5 * y + 2 by
          dsimp [a,b,c,d,s,y]; ring]
        positivity
      · apply sub_pos.mp
        rw [show (s+1)^2-(-(a+b)*(c+d)) = 5 * y + 15 by
          dsimp [a,b,c,d,s,y]; ring]
        positivity
      · apply Or.inr
        have h : 0 < d-c := by
          rw [show d-c = y + 8 by dsimp [d,c,y]; ring]
          positivity
        omega
    · let i : Fin 10 := ⟨(t-(-10)).toNat,by omega⟩
      have hi : (i.val : ℤ) + (-10) = t := by dsimp [i]; omega
      have finite : ∀ i : Fin 10, ∃ j : Fin 3,
          ((middle_18t1 ((i.val : ℤ) + (-10))).pairing j).certified (18 * ((i.val : ℤ) + (-10)) + 1) := by decide +kernel
      obtain ⟨j,hj⟩ := finite i
      rw [hi] at hj
      exact RootTuple.infinite hj
private def middle_18t8 (t : ℤ) : RootTuple :=
  if t = 9 then ⟨-3, -3, 2, 6⟩ else
  if t = 10 then ⟨-3, -1, 0, 6⟩ else
  if t = 11 then ⟨-2, -1, -1, 6⟩ else
  ⟨t - 5, -t + 14, -3 * t + 29, 3 * t - 30⟩

set_option maxRecDepth 4096 in
theorem progression_18t8 (t : ℤ) : (Reps (18 * t + 8)).Infinite := by
  by_cases hpos : 12 ≤ t
  · let y := t - 12
    have hy : 0 ≤ y := by dsimp [y]; omega
    let a := t - 5
    let b := 3 * t - 30
    let c := -t + 14
    let d := -3 * t + 29
    let s := 4 * t - 40
    rw [← show a^3+b^3+c^3+d^3 = 18 * t + 8 by dsimp [a,b,c,d]; ring]
    apply of_square_gap a b c d s
    · rw [show s = 4 * y + 8 by dsimp [s,y]; try ring]
      positivity
    · apply sub_pos.mp
      rw [show -(a+b)*(c+d)-s^2 = 8 * y + 1 by
        dsimp [a,b,c,d,s,y]; ring]
      positivity
    · apply sub_pos.mp
      rw [show (s+1)^2-(-(a+b)*(c+d)) = 16 by
        dsimp [a,b,c,d,s,y]; ring]
      positivity
    · apply Or.inr
      have h : 0 < c-d := by
        rw [show c-d = 2 * y + 9 by dsimp [c,d,y]; ring]
        positivity
      omega
  · by_cases hneg : t ≤ 0
    · let y := -t
      have hy : 0 ≤ y := by dsimp [y]; omega
      let a := t - 5
      let b := -3 * t + 29
      let c := -t + 14
      let d := 3 * t - 30
      let s := -2 * t + 19
      rw [← show a^3+b^3+c^3+d^3 = 18 * t + 8 by dsimp [a,b,c,d]; ring]
      apply of_square_gap a b c d s
      · rw [show s = 2 * y + 19 by dsimp [s,y]; try ring]
        positivity
      · apply sub_pos.mp
        rw [show -(a+b)*(c+d)-s^2 = 4 * y + 23 by
          dsimp [a,b,c,d,s,y]; ring]
        positivity
      · apply sub_pos.mp
        rw [show (s+1)^2-(-(a+b)*(c+d)) = 16 by
          dsimp [a,b,c,d,s,y]; ring]
        positivity
      · apply Or.inl
        have h : 0 < b-a := by
          rw [show b-a = 4 * y + 34 by dsimp [b,a,y]; ring]
          positivity
        omega
    · let i : Fin 11 := ⟨(t-(1)).toNat,by omega⟩
      have hi : (i.val : ℤ) + (1) = t := by dsimp [i]; omega
      have finite : ∀ i : Fin 11, ∃ j : Fin 3,
          ((middle_18t8 ((i.val : ℤ) + (1))).pairing j).certified (18 * ((i.val : ℤ) + (1)) + 8) := by decide +kernel
      obtain ⟨j,hj⟩ := finite i
      rw [hi] at hj
      exact RootTuple.infinite hj

theorem progression_54t2 (t : ℤ) : (Reps (54 * t + 2)).Infinite := by
  by_cases hpos : 0 ≤ t
  · let y := t
    have hy : 0 ≤ y := by dsimp [y]; omega
    let a := 29484 * t^2 + 2211 * t + 43
    let b := 9828 * t^2 + 485 * t + 4
    let c := -29484 * t^2 - 2157 * t - 41
    let d := -9828 * t^2 - 971 * t - 22
    let s := 39312 * t^2 + 2912 * t + 54
    rw [← show a^3+b^3+c^3+d^3 = 54 * t + 2 by dsimp [a,b,c,d]; ring]
    apply of_square_gap a b c d s
    · rw [show s = 39312 * y^2 + 2912 * y + 54 by dsimp [s,y]; try ring]
      positivity
    · apply sub_pos.mp
      rw [show -(a+b)*(c+d)-s^2 = 31968 * y^2 + 2368 * y + 45 by
        dsimp [a,b,c,d,s,y]; ring]
      positivity
    · apply sub_pos.mp
      rw [show (s+1)^2-(-(a+b)*(c+d)) = 46656 * y^2 + 3456 * y + 64 by
        dsimp [a,b,c,d,s,y]; ring]
      positivity
    · apply Or.inl
      have h : 0 < a-b := by
        rw [show a-b = 19656 * y^2 + 1726 * y + 39 by dsimp [a,b,y]; ring]
        positivity
      omega
  · let y := -t - 1
    have hy : 0 ≤ y := by dsimp [y]; omega
    let a := 29484 * t^2 + 2211 * t + 43
    let b := 9828 * t^2 + 485 * t + 4
    let c := -29484 * t^2 - 2157 * t - 41
    let d := -9828 * t^2 - 971 * t - 22
    let s := 39312 * t^2 + 2912 * t + 54
    rw [← show a^3+b^3+c^3+d^3 = 54 * t + 2 by dsimp [a,b,c,d]; ring]
    apply of_square_gap a b c d s
    · rw [show s = 39312 * y^2 + 75712 * y + 36454 by dsimp [s,y]; try ring]
      positivity
    · apply sub_pos.mp
      rw [show -(a+b)*(c+d)-s^2 = 31968 * y^2 + 61568 * y + 29645 by
        dsimp [a,b,c,d,s,y]; ring]
      positivity
    · apply sub_pos.mp
      rw [show (s+1)^2-(-(a+b)*(c+d)) = 46656 * y^2 + 89856 * y + 43264 by
        dsimp [a,b,c,d,s,y]; ring]
      positivity
    · apply Or.inl
      have h : 0 < a-b := by
        rw [show a-b = 19656 * y^2 + 37586 * y + 17969 by dsimp [a,b,y]; ring]
        positivity
      omega
private def middle_54t20 (t : ℤ) : RootTuple :=
  if t = 3 then ⟨-3, -2, 1, 6⟩ else
  if t = 4 then ⟨-8, -2, 3, 9⟩ else
  ⟨3 * t - 11, -3 * t + 10, t + 2, -t + 7⟩

set_option maxRecDepth 4096 in
theorem progression_54t20 (t : ℤ) : (Reps (54 * t + 20)).Infinite := by
  by_cases hpos : 6 ≤ t
  · let y := t - 6
    have hy : 0 ≤ y := by dsimp [y]; omega
    let a := 3 * t - 11
    let b := t + 2
    let c := -3 * t + 10
    let d := -t + 7
    let s := 4 * t - 14
    rw [← show a^3+b^3+c^3+d^3 = 54 * t + 20 by dsimp [a,b,c,d]; ring]
    apply of_square_gap a b c d s
    · rw [show s = 4 * y + 10 by dsimp [s,y]; try ring]
      positivity
    · apply sub_pos.mp
      rw [show -(a+b)*(c+d)-s^2 = 8 * y + 5 by
        dsimp [a,b,c,d,s,y]; ring]
      positivity
    · apply sub_pos.mp
      rw [show (s+1)^2-(-(a+b)*(c+d)) = 16 by
        dsimp [a,b,c,d,s,y]; ring]
      positivity
    · apply Or.inr
      have h : 0 < d-c := by
        rw [show d-c = 2 * y + 9 by dsimp [d,c,y]; ring]
        positivity
      omega
  · by_cases hneg : t ≤ 0
    · let y := -t
      have hy : 0 ≤ y := by dsimp [y]; omega
      let a := 3 * t - 11
      let b := t + 2
      let c := -3 * t + 10
      let d := -t + 7
      let s := -4 * t + 12
      rw [← show a^3+b^3+c^3+d^3 = 54 * t + 20 by dsimp [a,b,c,d]; ring]
      apply of_square_gap a b c d s
      · rw [show s = 4 * y + 12 by dsimp [s,y]; try ring]
        positivity
      · apply sub_pos.mp
        rw [show -(a+b)*(c+d)-s^2 = 8 * y + 9 by
          dsimp [a,b,c,d,s,y]; ring]
        positivity
      · apply sub_pos.mp
        rw [show (s+1)^2-(-(a+b)*(c+d)) = 16 by
          dsimp [a,b,c,d,s,y]; ring]
        positivity
      · apply Or.inl
        have h : 0 < b-a := by
          rw [show b-a = 2 * y + 13 by dsimp [b,a,y]; ring]
          positivity
        omega
    · let i : Fin 5 := ⟨(t-(1)).toNat,by omega⟩
      have hi : (i.val : ℤ) + (1) = t := by dsimp [i]; omega
      have finite : ∀ i : Fin 5, ∃ j : Fin 3,
          ((middle_54t20 ((i.val : ℤ) + (1))).pairing j).certified (54 * ((i.val : ℤ) + (1)) + 20) := by decide +kernel
      obtain ⟨j,hj⟩ := finite i
      rw [hi] at hj
      exact RootTuple.infinite hj

theorem progression_216tm16 (t : ℤ) : (Reps (216 * t - 16)).Infinite := by
  by_cases hpos : 1 ≤ t
  · let y := t - 1
    have hy : 0 ≤ y := by dsimp [y]; omega
    let a := 14742 * t^2 - 2157 * t + 82
    let b := 4914 * t^2 - 971 * t + 44
    let c := -14742 * t^2 + 2211 * t - 86
    let d := -4914 * t^2 + 485 * t - 8
    let s := 19656 * t^2 - 2912 * t + 108
    rw [← show a^3+b^3+c^3+d^3 = 216 * t - 16 by dsimp [a,b,c,d]; ring]
    apply of_square_gap a b c d s
    · rw [show s = 19656 * y^2 + 36400 * y + 16852 by dsimp [s,y]; try ring]
      positivity
    · apply sub_pos.mp
      rw [show -(a+b)*(c+d)-s^2 = 31968 * y^2 + 59200 * y + 27412 by
        dsimp [a,b,c,d,s,y]; ring]
      positivity
    · apply sub_pos.mp
      rw [show (s+1)^2-(-(a+b)*(c+d)) = 7344 * y^2 + 13600 * y + 6293 by
        dsimp [a,b,c,d,s,y]; ring]
      positivity
    · apply Or.inl
      have h : 0 < a-b := by
        rw [show a-b = 9828 * y^2 + 18470 * y + 8680 by dsimp [a,b,y]; ring]
        positivity
      omega
  · let y := -t
    have hy : 0 ≤ y := by dsimp [y]; omega
    let a := 14742 * t^2 - 2157 * t + 82
    let b := 4914 * t^2 - 971 * t + 44
    let c := -14742 * t^2 + 2211 * t - 86
    let d := -4914 * t^2 + 485 * t - 8
    let s := 19656 * t^2 - 2912 * t + 108
    rw [← show a^3+b^3+c^3+d^3 = 216 * t - 16 by dsimp [a,b,c,d]; ring]
    apply of_square_gap a b c d s
    · rw [show s = 19656 * y^2 + 2912 * y + 108 by dsimp [s,y]; try ring]
      positivity
    · apply sub_pos.mp
      rw [show -(a+b)*(c+d)-s^2 = 31968 * y^2 + 4736 * y + 180 by
        dsimp [a,b,c,d,s,y]; ring]
      positivity
    · apply sub_pos.mp
      rw [show (s+1)^2-(-(a+b)*(c+d)) = 7344 * y^2 + 1088 * y + 37 by
        dsimp [a,b,c,d,s,y]; ring]
      positivity
    · apply Or.inl
      have h : 0 < a-b := by
        rw [show a-b = 9828 * y^2 + 1186 * y + 38 by dsimp [a,b,y]; ring]
        positivity
      omega
private def middle_216t92 (t : ℤ) : RootTuple :=
  if t = 50 then ⟨-4, 1, 16, 19⟩ else
  if t = 51 then ⟨-14, -8, 13, 23⟩ else
  if t = 52 then ⟨-11, -8, 10, 23⟩ else
  if t = 53 then ⟨-17, -3, 18, 22⟩ else
  if t = 54 then ⟨-11, -9, -2, 24⟩ else
  if t = 55 then ⟨-12, 7, 16, 21⟩ else
  if t = 56 then ⟨-10, 7, 13, 22⟩ else
  if t = 57 then ⟨-18, 9, 19, 22⟩ else
  ⟨3 * t - 164, -3 * t + 160, t - 35, -t + 71⟩

set_option maxRecDepth 4096 in
theorem progression_216t92 (t : ℤ) : (Reps (216 * t + 92)).Infinite := by
  by_cases hpos : 86 ≤ t
  · let y := t - 86
    have hy : 0 ≤ y := by dsimp [y]; omega
    let a := 3 * t - 164
    let b := t - 35
    let c := -3 * t + 160
    let d := -t + 71
    let s := 4 * t - 216
    rw [← show a^3+b^3+c^3+d^3 = 216 * t + 92 by dsimp [a,b,c,d]; ring]
    apply of_square_gap a b c d s
    · rw [show s = 4 * y + 128 by dsimp [s,y]; try ring]
      positivity
    · apply sub_pos.mp
      rw [show -(a+b)*(c+d)-s^2 = 8 * y + 1 by
        dsimp [a,b,c,d,s,y]; ring]
      positivity
    · apply sub_pos.mp
      rw [show (s+1)^2-(-(a+b)*(c+d)) = 256 by
        dsimp [a,b,c,d,s,y]; ring]
      positivity
    · apply Or.inl
      have h : 0 < a-b := by
        rw [show a-b = 2 * y + 43 by dsimp [a,b,y]; ring]
        positivity
      omega
  · by_cases hneg : t ≤ 0
    · let y := -t
      have hy : 0 ≤ y := by dsimp [y]; omega
      let a := 3 * t - 164
      let b := t - 35
      let c := -3 * t + 160
      let d := -t + 71
      let s := -4 * t + 214
      rw [← show a^3+b^3+c^3+d^3 = 216 * t + 92 by dsimp [a,b,c,d]; ring]
      apply of_square_gap a b c d s
      · rw [show s = 4 * y + 214 by dsimp [s,y]; try ring]
        positivity
      · apply sub_pos.mp
        rw [show -(a+b)*(c+d)-s^2 = 8 * y + 173 by
          dsimp [a,b,c,d,s,y]; ring]
        positivity
      · apply sub_pos.mp
        rw [show (s+1)^2-(-(a+b)*(c+d)) = 256 by
          dsimp [a,b,c,d,s,y]; ring]
        positivity
      · apply Or.inl
        have h : 0 < b-a := by
          rw [show b-a = 2 * y + 129 by dsimp [b,a,y]; ring]
          positivity
        omega
    · let i : Fin 85 := ⟨(t-(1)).toNat,by omega⟩
      have hi : (i.val : ℤ) + (1) = t := by dsimp [i]; omega
      have finite : ∀ i : Fin 85, ∃ j : Fin 3,
          ((middle_216t92 ((i.val : ℤ) + (1))).pairing j).certified (216 * ((i.val : ℤ) + (1)) + 92) := by decide +kernel
      obtain ⟨j,hj⟩ := finite i
      rw [hi] at hj
      exact RootTuple.infinite hj

theorem progression_83x38 (t : ℤ) : (Reps (8964 * t + 3818)).Infinite := by
  by_cases hpos : 0 ≤ t
  · let y := t
    have hy : 0 ≤ y := by dsimp [y]; omega
    let a := 29484 * t^2 + 25143 * t + 5371
    let b := 9828 * t^2 + 8129 * t + 1682
    let c := -29484 * t^2 - 25089 * t - 5348
    let d := -9828 * t^2 - 8615 * t - 1889
    let s := 39312 * t^2 + 33488 * t + 7144
    rw [← show a^3+b^3+c^3+d^3 = 8964 * t + 3818 by dsimp [a,b,c,d]; ring]
    apply of_square_gap a b c d s
    · rw [show s = 39312 * y^2 + 33488 * y + 7144 by dsimp [s,y]; try ring]
      positivity
    · apply sub_pos.mp
      rw [show -(a+b)*(c+d)-s^2 = 31968 * y^2 + 27232 * y + 5825 by
        dsimp [a,b,c,d,s,y]; ring]
      positivity
    · apply sub_pos.mp
      rw [show (s+1)^2-(-(a+b)*(c+d)) = 46656 * y^2 + 39744 * y + 8464 by
        dsimp [a,b,c,d,s,y]; ring]
      positivity
    · apply Or.inl
      have h : 0 < a-b := by
        rw [show a-b = 19656 * y^2 + 17014 * y + 3689 by dsimp [a,b,y]; ring]
        positivity
      omega
  · let y := -t - 1
    have hy : 0 ≤ y := by dsimp [y]; omega
    let a := 29484 * t^2 + 25143 * t + 5371
    let b := 9828 * t^2 + 8129 * t + 1682
    let c := -29484 * t^2 - 25089 * t - 5348
    let d := -9828 * t^2 - 8615 * t - 1889
    let s := 39312 * t^2 + 33488 * t + 7144
    rw [← show a^3+b^3+c^3+d^3 = 8964 * t + 3818 by dsimp [a,b,c,d]; ring]
    apply of_square_gap a b c d s
    · rw [show s = 39312 * y^2 + 45136 * y + 12968 by dsimp [s,y]; try ring]
      positivity
    · apply sub_pos.mp
      rw [show -(a+b)*(c+d)-s^2 = 31968 * y^2 + 36704 * y + 10561 by
        dsimp [a,b,c,d,s,y]; ring]
      positivity
    · apply sub_pos.mp
      rw [show (s+1)^2-(-(a+b)*(c+d)) = 46656 * y^2 + 53568 * y + 15376 by
        dsimp [a,b,c,d,s,y]; ring]
      positivity
    · apply Or.inl
      have h : 0 < a-b := by
        rw [show a-b = 19656 * y^2 + 22298 * y + 6331 by dsimp [a,b,y]; ring]
        positivity
      omega

end FourCubeRepresentations

namespace FourCubeRepresentations

open Function

private def step {R : Type*} [CommRing R] (z : R × R) : R × R :=
  (-3041*z.1-177840*z.2, -52*z.1-3041*z.2)

private def orbit (R : Type*) [CommRing R] (n : ℕ) : R × R :=
  step^[n] (1,0)

private theorem orbit_succ (R : Type*) [CommRing R] (n : ℕ) :
    orbit R (n+1) = step (orbit R n) := Function.iterate_succ_apply' ..

private def fourCubes {R : Type*} [CommRing R] (a b c d : R) : R := a^3+b^3+c^3+d^3

-- Watkins's printed third coordinate of the B vector needs a minus sign.
private def constantTerm {R : Type*} [CommRing R] (z : R × R) : R :=
  fourCubes (27*z.1-928*z.2) (-9*z.1-602*z.2) (25*z.1-2937*z.2) (-19*z.1+2746*z.2)

private def roots (K A B : ℤ) : Fin 4 → ℤ :=
  ![10*K+27*A-928*B, -19*K-9*A-602*B, -24*K+25*A-2937*B, 27*K-19*A+2746*B]

private theorem roots_sum (K A B : ℤ) :
    ∑ i, (roots K A B i)^3 = 1494*K*(A^2-3420*B^2)+constantTerm (A,B) := by
  simp only [Fin.sum_univ_four]
  change fourCubes (10*K+27*A-928*B) (-19*K-9*A-602*B) (-24*K+25*A-2937*B)
    (27*K-19*A+2746*B) = _
  unfold constantTerm fourCubes
  ring

private theorem recover_A {K A B K' A' B' : ℤ} (h : roots K A B = roots K' A' B') :
    A = A' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  change 10*K+27*A-928*B = 10*K'+27*A'-928*B' at h0
  change -19*K-9*A-602*B = -19*K'-9*A'-602*B' at h1
  change -24*K+25*A-2937*B = -24*K'+25*A'-2937*B' at h2
  linarith only [h0,h1,h2]

private theorem orbit_norm (n : ℕ) :
    (orbit ℤ n).1^2-3420*(orbit ℤ n).2^2 = 1 := by
  induction n with
  | zero => norm_num [orbit]
  | succ n hn =>
    have h : (step (orbit ℤ n)).1^2-3420*(step (orbit ℤ n)).2^2 =
        (orbit ℤ n).1^2-3420*(orbit ℤ n).2^2 := by simp only [step]; ring
    simpa only [orbit, Function.iterate_succ_apply'] using h.trans hn

private theorem orbit_sign (n : ℕ) :
    (0 < (orbit ℤ n).1 ∧ 0 ≤ (orbit ℤ n).2) ∨
    ((orbit ℤ n).1 < 0 ∧ (orbit ℤ n).2 ≤ 0) := by
  induction n with
  | zero => norm_num [orbit]
  | succ n ih =>
    simp only [orbit, Function.iterate_succ_apply', step] at ih ⊢
    rcases ih with ⟨hA,hB⟩ | ⟨hA,hB⟩
    · right; constructor <;> linarith only [hA,hB]
    · left; constructor <;> linarith only [hA,hB]

private theorem orbit_strict : StrictMono (fun n : ℕ => |(orbit ℤ n).1|) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := orbit_sign n
  rw [orbit_succ]
  change |(orbit ℤ n).1| < |(-3041*(orbit ℤ n).1-177840*(orbit ℤ n).2)|
  rcases h with ⟨hA,hB⟩ | ⟨hA,hB⟩
  · rw [abs_of_pos hA,abs_of_nonpos (by linarith only [hA,hB])]
    linarith only [hA,hB]
  · rw [abs_of_neg hA,abs_of_nonneg (by linarith only [hA,hB])]
    linarith only [hA,hB]

private theorem orbit_cast (c n : ℕ) :
    ((orbit ℤ n).1 : ZMod c) = (orbit (ZMod c) n).1 ∧
      ((orbit ℤ n).2 : ZMod c) = (orbit (ZMod c) n).2 := by
  induction n with
  | zero => norm_num [orbit]
  | succ n hn =>
    simp only [orbit_succ, step, Int.cast_sub, Int.cast_mul,
      Int.cast_neg, Int.cast_ofNat, hn.1, hn.2, eq_self, and_self]

private theorem constant_cast (c n : ℕ) :
    (↑(constantTerm (orbit ℤ n)) : ZMod c) = constantTerm (orbit (ZMod c) n) := by
  obtain ⟨h₁,h₂⟩ := orbit_cast c n
  simp only [constantTerm, fourCubes, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_neg, Int.cast_ofNat, Int.cast_pow, h₁, h₂]

-- The index for each demanded residue was obtained by taking the cube sum
-- in the orbit and reducing modulo 1494. The unused entry is immaterial.
private def witnessIndex (r : Fin 83) : ℕ :=
  (#[
    205, 211, 136, 49, 139, 16, 172, 13, 88, 82, 232, 217,
    169, 28, 193, 244, 64, 10, 238, 124, 112, 142, 85, 196,
    127, 130, 163, 79, 223, 160, 184, 55, 229, 103, 76, 118,
    154, 214, 175, 220, 67, 145, 166, 58, 157, 148, 0, 25,
    34, 181, 43, 22, 190, 97, 52, 91, 31, 241, 199, 226,
    106, 178, 61, 37, 100, 202, 40, 7, 4, 73, 208, 19,
    235, 1, 115, 133, 187, 121, 70, 151, 46, 94, 109] : Array ℕ)[r.val]!

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem orbit_residues : ∀ r : Fin 83, (18*r.val+2)%83 ≠ 0 →
    constantTerm (orbit (ZMod 1494) (witnessIndex r)) = (18*(r.val : ZMod 1494)+2) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem orbit_period : orbit (ZMod 1494) 738 = (1,0) := by
  decide +kernel

private theorem orbit_period_mul (n : ℕ) : orbit (ZMod 1494) (738*n) = (1,0) := by
  induction n with
  | zero => rfl
  | succ n hn =>
    rw [Nat.mul_succ]
    change step^[738*n+738] (1,0) = (1,0)
    rw [Function.iterate_add_apply]
    change step^[738*n] (orbit (ZMod 1494) 738) = _
    rw [orbit_period]
    exact hn

/-- Watkins's Pell construction supplies infinitely many values of the first
coordinate of the Pell pair. Each gives a different quadruple of cubes. -/
theorem watkins (k : ℤ) (hk : k % 18 = 2) (h83 : k % 83 ≠ 0) : (Reps k).Infinite := by
  let r : Fin 83 := ⟨(((k-2)/18)%83).toNat,by omega⟩
  have hr : (r.val : ℤ) = ((k-2)/18)%83 := by dsimp [r]; omega
  have hkmod : k ≡ 18*(r.val : ℤ)+2 [ZMOD 1494] := by
    rw [Int.ModEq,hr]
    omega
  have he83 := (hkmod.of_dvd (show (83 : ℤ) ∣ 1494 by norm_num)).eq
  have hres : (18*r.val+2)%83 ≠ 0 := by
    have h : (18*(r.val : ℤ)+2)%83 ≠ 0 := by omega
    exact_mod_cast h
  let offset := witnessIndex r
  let indices (n : ℕ) := offset+738*n
  have orbit_eq (n : ℕ) : orbit (ZMod 1494) (indices n) = orbit (ZMod 1494) offset := by
    change step^[offset+738*n] (1,0) = _
    rw [Function.iterate_add_apply]
    change step^[offset] (orbit (ZMod 1494) (738*n)) = _
    rw [orbit_period_mul]
    rfl
  let v (n : ℕ) := orbit ℤ (indices n)
  have hmod (n : ℕ) : constantTerm (v n) ≡ k [ZMOD 1494] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ 1494).mp
    change (↑(constantTerm (orbit ℤ (indices n))) : ZMod 1494) = (k : ZMod 1494)
    rw [constant_cast,orbit_eq]
    have h₁ := orbit_residues r hres
    have h₂ := (ZMod.intCast_eq_intCast_iff _ _ 1494).mpr hkmod
    push_cast at h₂
    exact h₁.trans h₂.symm
  let K (n : ℕ) := (k-constantTerm (v n))/1494
  have hK (n : ℕ) : 1494*K n+constantTerm (v n) = k := by
    obtain ⟨q,hq⟩ := (hmod n).dvd
    dsimp [K]
    omega
  let f (n : ℕ) := roots (K n) (v n).1 (v n).2
  have hinj : Injective f := by
    intro n m h
    have h1 := recover_A h
    have h2 : indices n = indices m := orbit_strict.injective (congrArg (fun x : ℤ => |x|) h1)
    dsimp [indices] at h2
    omega
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨n,rfl⟩
  change (∑ i, (roots (K n) (v n).1 (v n).2 i)^3) = k
  rw [roots_sum, orbit_norm (indices n), mul_one]
  exact hK n

end FourCubeRepresentations

namespace FourCubeRepresentations

private theorem progression_18t7 (t : ℤ) : (Reps (18*t+7)).Infinite := by
  let a := 2+t
  let b := -1+6*t
  let c := -2+8*t
  let d := 2-9*t
  have hrep : a^3+b^3+c^3+d^3 = 18*t+7 := by dsimp [a,b,c,d]; ring
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · let j := -t
    have hj : 0 < j := by dsimp [j]; omega
    have hprod : -(a+b)*(c+d) = (7*j-1)*j := by dsimp [a,b,c,d,j]; ring
    have hD : 0 < -(a+b)*(c+d) := by rw [hprod]; exact mul_pos (by omega) hj
    have hDsq : ¬ IsSquare (-(a+b)*(c+d)) := by
      rw [hprod]
      intro h
      obtain ⟨x,hx⟩ := h
      have hcop : IsCoprime (7*j-1) j := ⟨-1,7,by ring⟩
      obtain ⟨z,hz | hz⟩ := Int.sq_of_isCoprime hcop (by simpa [pow_two] using hx)
      · have hne : ∀ r : ZMod 7, r^2 ≠ 6 := by decide
        have hh := congrArg (fun k : ℤ => (k : ZMod 7)) hz
        push_cast at hh
        rw [show (7 : ZMod 7) = 0 by decide,zero_mul,zero_sub,
          show -(1 : ZMod 7) = 6 by decide] at hh
        exact hne _ hh.symm
      · linarith only [hz,sq_nonneg z,show 0 < 7*j-1 by omega]
    rw [← hrep]
    exact of_nonsquare_product a b c d hD hDsq (Or.inl (by dsimp [a,b]; omega))
  · simpa only [mul_zero,zero_add,show (2:ℤ)^3+(-1)^3=7 by norm_num] using of_two_cubes 2 (-1)
  · have hprod : -(a+c)*(b+d) = (3*t-1)*(9*t) := by dsimp [a,b,c,d]; ring
    have hD : 0 < -(a+c)*(b+d) := by rw [hprod]; exact mul_pos (by omega) (by omega)
    have hDsq : ¬ IsSquare (-(a+c)*(b+d)) := by
      rw [hprod]
      intro h
      obtain ⟨x,hx⟩ := h
      have hcop : IsCoprime (3*t-1) (9*t) := ⟨-3*t-1,t,by ring⟩
      obtain ⟨z,hz | hz⟩ := Int.sq_of_isCoprime hcop (by simpa [pow_two] using hx)
      · have hne : ∀ r : ZMod 3, r^2 ≠ 2 := by decide
        have hh := congrArg (fun k : ℤ => (k : ZMod 3)) hz
        push_cast at hh
        rw [show (3 : ZMod 3) = 0 by decide,zero_mul,zero_sub,
          show -(1 : ZMod 3) = 2 by decide] at hh
        exact hne _ hh.symm
      · linarith only [hz,sq_nonneg z,show 0 < 3*t-1 by omega]
    rw [← hrep,show a^3+b^3+c^3+d^3=a^3+c^3+b^3+d^3 by ring]
    exact of_nonsquare_product a c b d hD hDsq (Or.inl (by dsimp [a,c]; omega))

private theorem linear_of_mod (k n r : ℤ) (h : k%n=r) : k=n*(k/n)+r := by
  rw [← h,Int.mul_ediv_add_emod]

private theorem residue_two (k : ℤ) (hk : k % 18 = 2) : (Reps k).Infinite := by
  by_cases h83 : k % 83 ≠ 0
  · exact watkins k hk h83
  · have h54 : k%54=2 ∨ k%54=20 ∨ k%54=38 := by
      clear h83
      have hh : (k%54)%18 = 2 := by rwa [Int.emod_emod_of_dvd k (by norm_num)]
      omega
    rcases h54 with h | h | h
    · rw [linear_of_mod k 54 2 h]
      exact progression_54t2 _
    · rw [linear_of_mod k 54 20 h]
      exact progression_54t20 _
    · have h216 : k%108=38 ∨ k%216=92 ∨ k%216=200 := by
        clear h83 hk
        have h₁ : (k%216)%54 = 38 := by rwa [Int.emod_emod_of_dvd k (by norm_num)]
        have h₂ : (k%216)%108 = k%108 := Int.emod_emod_of_dvd k (by norm_num)
        omega
      rcases h216 with h | h | h
      · let q := k/83
        have hq : k = 83*q := by dsimp [q]; omega
        have hcong : k ≡ 83*46 [ZMOD 108] := by
          change k%108 = (83*46)%108
          norm_num
          exact h
        rw [hq] at hcong
        have hi := (hcong.mul_left 95).eq
        rw [show 95*(83*q) = q+(73*q)*108 by ring,Int.add_mul_emod_self_right] at hi
        have hq46 : q%108=46 := by
          convert hi using 1 <;> norm_num
        have he : k=8964*(q/108)+3818 := by
          linarith only [hq,linear_of_mod q 108 46 hq46]
        rw [he]
        exact progression_83x38 _
      · rw [linear_of_mod k 216 92 h]
        exact progression_216t92 _
      · have he : k=216*(k/216+1)-16 := by
          linarith only [linear_of_mod k 216 200 h]
        rw [he]
        exact progression_216tm16 _

theorem all_nonexceptional : OMA.R_mo_478556_R1.H1 := by
  intro k hk h3 h4 h5
  change (Reps k).Infinite
  have hc : k % 6 = 0 ∨ k % 18 = 1 ∨ k % 18 = 17 ∨ k % 18 = 7 ∨
      k % 18 = 11 ∨ k % 18 = 8 ∨ k % 18 = 10 ∨ k % 18 = 2 ∨ k % 18 = 16 := by omega
  rcases hc with h | h | h | h | h | h | h | h | h
  · have he : k = 6*((k/6).toNat : ℤ) := by omega
    rw [he]
    exact multiples_six _
  · rw [show k=18*(k/18)+1 by omega]
    exact progression_18t1 _
  · have he : -k=18*((-k)/18)+1 := by omega
    simpa only [← he,neg_neg] using of_neg (progression_18t1 ((-k)/18))
  · rw [show k=18*(k/18)+7 by omega]
    exact progression_18t7 _
  · have he : -k=18*((-k)/18)+7 := by omega
    simpa only [← he,neg_neg] using of_neg (progression_18t7 ((-k)/18))
  · rw [show k=18*(k/18)+8 by omega]
    exact progression_18t8 _
  · have he : -k=18*((-k)/18)+8 := by omega
    simpa only [← he,neg_neg] using of_neg (progression_18t8 ((-k)/18))
  · exact residue_two k h
  · simpa only [neg_neg] using of_neg (residue_two (-k) (by omega))

end FourCubeRepresentations

theorem OMA.solution : OMA.R_mo_478556_R1.H1 :=
  FourCubeRepresentations.all_nonexceptional
