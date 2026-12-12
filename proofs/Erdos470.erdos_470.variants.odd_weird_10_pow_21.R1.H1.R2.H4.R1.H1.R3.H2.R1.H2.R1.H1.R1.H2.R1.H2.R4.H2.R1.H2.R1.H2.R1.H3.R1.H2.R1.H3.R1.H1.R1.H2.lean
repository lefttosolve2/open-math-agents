import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H1.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H1.R1
-- Credit: @Smart-turtle
-- H2 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, true), (31, 1, true), (43, 1, true), (2473, 1, false)] 2475 2 (10 ^ 21)


namespace W2473

private def Scaled (d n : ℕ) := ∃ k : ℕ, n = d * k ∧ (k = 1 ∨ 23 ≤ k)

private theorem scaledMul {a b x y : ℕ} (ha : Scaled a x) (hb : Scaled b y) :
    Scaled (a*b) (x*y) := by
  obtain ⟨r, rfl, hr⟩ := ha
  obtain ⟨s, rfl, hs⟩ := hb
  refine ⟨r*s, Nat.mul_mul_mul_comm _ _ _ _, ?_⟩
  rcases hr with rfl | hr
  · simpa only [one_mul] using hs
  · exact Or.inr (hr.trans (Nat.le_mul_of_pos_right r (by omega)))

private theorem scaledPow {p e f : ℕ} (h : e ≤ f) (hc : e = f ∨ 23 ≤ p) :
    Scaled (p^e) (p^f) := by
  refine ⟨p^(f-e), by rw [← pow_add, Nat.add_sub_of_le h], ?_⟩
  by_cases eq : e = f
  · exact Or.inl (by rw [eq, Nat.sub_self, pow_zero])
  · have hp := hc.resolve_left eq
    have b := Nat.pow_le_pow_right (show 0 < p by omega) (show 1 ≤ f-e by omega)
    rw [pow_one] at b
    exact Or.inr (hp.trans b)

private theorem slotsScale {slots : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs)
    (hc : ∀ s ∈ slots, s.2.2 = true ∨ 23 ≤ s.1) :
    Scaled (slots.map fun s => s.1 ^ s.2.1).prod (xs.map fun (p,e) => p ^ e).prod := by
  induction h with
  | nil => exact ⟨1, rfl, Or.inl rfl⟩
  | @cons s x _ _ hs _ ih =>
    simp only [List.map_cons, List.prod_cons]
    apply scaledMul _ (ih fun a ha => hc a (List.mem_cons_of_mem _ ha))
    rw [hs.2.1]
    exact scaledPow hs.2.2.1 ((hc s (by simp)).imp hs.2.2.2 (by rw [hs.2.1]; exact id))

theorem extract (xs ys : List (ℕ × ℕ))
    (h : List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        ([(3,1,true),(5,1,true),(13,1,true),(19,1,true),(23,1,true),(31,1,true),
          (43,1,true),(2473,1,false)] : List (ℕ × ℕ × Bool)) xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 2475) ∧ ys.length = 2) :
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    ∃ x y : ℕ, 2475 ≤ x ∧ x < y ∧ x.Prime ∧ y.Prime ∧ 280912014435*x*y ∣ n ∧
      (n ≠ 280912014435*x*y → 23*(280912014435*x*y) ≤ n) := by
  obtain ⟨hx, hy, len⟩ := h
  obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp len
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨start, _, px, _, ex, xy, _, py, _, ey, _⟩ := hy
  have base : Scaled 280912014435 (xs.map fun (p,e) => p ^ e).prod :=
    slotsScale hx (by decide)
  have sx : Scaled x.1 (x.1^x.2) := by
    simpa only [pow_one] using scaledPow (show 1 ≤ x.2 from ex) (Or.inr (show 23 ≤ x.1 by omega))
  have sy : Scaled y.1 (y.1^y.2) := by
    simpa only [pow_one] using scaledPow (show 1 ≤ y.2 from ey) (Or.inr (show 23 ≤ y.1 by omega))
  refine ⟨x.1, y.1, start, by omega, px, py, ?_⟩
  rw [List.map_append, List.prod_append]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    ← mul_assoc _ (x.1 ^ x.2) (y.1 ^ y.2)]
  obtain ⟨k, eq, hk⟩ := scaledMul (scaledMul base sx) sy
  refine ⟨⟨k,eq⟩, ?_⟩
  rw [eq]
  intro ne
  rcases hk with rfl | hk
  · exact False.elim (ne (mul_one _))
  · rw [mul_comm 23]
    exact Nat.mul_le_mul_left _ hk

end W2473

namespace W2473

open ArithmeticFunction

private theorem sigmaPrime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_properDivisors_eq_one_iff_prime.mpr hp, Nat.add_comm]

private theorem sigmaBase : sigma 1 280912014435 = 561801461760 := by
  rw [show (280912014435 : ℕ) = 3*5*13*19*23*31*43*2473 by decide,
    isMultiplicative_sigma.map_mul_of_coprime
      (show Nat.Coprime (3*5*13*19*23*31*43) 2473 by decide),
    isMultiplicative_sigma.map_mul_of_coprime
      (show Nat.Coprime (3*5*13*19*23*31) 43 by decide),
    isMultiplicative_sigma.map_mul_of_coprime
      (show Nat.Coprime (3*5*13*19*23) 31 by decide),
    isMultiplicative_sigma.map_mul_of_coprime
      (show Nat.Coprime (3*5*13*19) 23 by decide),
    isMultiplicative_sigma.map_mul_of_coprime
      (show Nat.Coprime (3*5*13) 19 by decide),
    isMultiplicative_sigma.map_mul_of_coprime
      (show Nat.Coprime (3*5) 13 by decide),
    isMultiplicative_sigma.map_mul_of_coprime
      (show Nat.Coprime (3) 5 by decide),
    sigmaPrime (by norm_num : Nat.Prime 3),
    sigmaPrime (by norm_num : Nat.Prime 5),
    sigmaPrime (by norm_num : Nat.Prime 13),
    sigmaPrime (by norm_num : Nat.Prime 19),
    sigmaPrime (by norm_num : Nat.Prime 23),
    sigmaPrime (by norm_num : Nat.Prime 31),
    sigmaPrime (by norm_num : Nat.Prime 43),
    sigmaPrime (by norm_num : Nat.Prime 2473)]
  decide +kernel

private theorem coprimeBase {p : ℕ} (hp : 2475 ≤ p) (pp : p.Prime) :
    Nat.Coprime 280912014435 p := by
  have aux (d : ℕ) (hd : 0 < d) (hl : d ≤ 2473) : Nat.Coprime d p :=
    (Nat.coprime_of_lt_prime hd.ne' (by omega) pp).symm
  rw [show (280912014435 : ℕ) = 3*5*13*19*23*31*43*2473 by decide]
  repeat' first | apply Nat.Coprime.mul_left | exact aux _ (by decide) (by decide)

private theorem sigmaOne {x : ℕ} (hx : 2475 ≤ x) (px : x.Prime) :
    sigma 1 (280912014435*x) = 561801461760*(x+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (coprimeBase hx px),
    sigmaBase, sigmaPrime px]

theorem lower {x : ℕ} (hx : 2475 ≤ x) (px : x.Prime) (hd : (280912014435*x).Deficient) :
    24897 ≤ x := by
  have hs := sigmaOne hx px
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
  unfold Nat.Deficient at hd
  have h : 24895 ≤ x := by omega
  by_contra! small
  rcases (show x = 24895 ∨ x = 24896 by omega) with rfl | rfl <;> norm_num at px

theorem sigmaAll {x y : ℕ} (hx : 2475 ≤ x) (hxy : x < y) (px : x.Prime) (py : y.Prime) :
    sigma 1 (280912014435*x*y) = 561801461760*(x+1)*(y+1) := by
  have cy := (coprimeBase (by omega : 2475 ≤ y) py).mul_left
    (Nat.coprime_of_lt_prime px.ne_zero hxy py).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime cy, sigmaOne hx px, sigmaPrime py]

end W2473

namespace W2473

private def scan : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, f => f n && scan n f

private theorem scan_ok {n i : ℕ} {f : ℕ → Bool} (h : scan n f = true) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [scan, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · exact h.1
    · exact ih h.2 lt

-- If the excess is 30 then (752237*x - 18726715392) divides the constant below.
private def admissible (x : ℕ) : Bool :=
  350703956301175293331 % (752237*x - 18726715392) != 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem checked :
    scan 187 (fun i => scan 187 (fun j => admissible (24897 + (187*i+j)))) = true := by
  decide +kernel

private theorem excludeThirty {x y : ℕ} (hx : 24897 ≤ x) (hy : x < y)
    (hu : x < 59665)
    (eq : 561801461760*(x+1)*(y+1) = 2*(280912014435*x*y)+30) : False := by
  let a := 752237*x - 18726715392
  let b := 752237*y - 18726715392
  have lo : 18726715392 ≤ 752237*x :=
    le_trans (by decide : 18726715392 ≤ 752237*24897) (Nat.mul_le_mul_left _ hx)
  have ha : a + 18726715392 = 752237*x := Nat.sub_add_cancel lo
  have hb : b + 18726715392 = 752237*y :=
    Nat.sub_add_cancel (lo.trans (Nat.mul_le_mul_left _ hy.le))
  have key : 350703956301175293331 = a*b := by
    have e := congrArg₂ (· * ·) ha hb
    nlinarith only [ha, hb, e, eq]
  have test := scan_ok (scan_ok checked (show (x-24897)/187 < 187 by omega))
    (show (x-24897)%187 < 187 by omega)
  rw [show 24897 + (187*((x-24897)/187)+(x-24897)%187) = x by omega] at test
  have bad : 350703956301175293331 % a = 0 := Nat.mod_eq_zero_of_dvd ⟨b,key⟩
  change (350703956301175293331 % a != 0) = true at test
  simp [bad] at test

theorem excess {x y E : ℕ} (hx : 24897 ≤ x) (hxy : x<y) (h : 280912014435*x*y < 10^21)
    (ep : 0<E) (he : 561801461760*(x+1)*(y+1)=2*(280912014435*x*y)+E) :
    31 ≤ E ∧ E+31 ≤ (561801461760-280912014435)*(1+x+y) := by
  constructor
  · have hu : x < 59665 := by
      by_contra! high
      have lo := Nat.mul_le_mul_left 280912014435 (Nat.mul_le_mul high (high.trans hxy.le))
      rw [← mul_assoc 280912014435 x y] at lo
      omega
    by_contra! small
    have thirty : E = 30 := by
      have left : 30 ∣ 561801461760*(x+1)*(y+1) :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 30 ∣ 561801461760) _) _
      rw [he] at left
      have right : 30 ∣ 2*(280912014435*x*y) := by
        rw [← mul_assoc, ← mul_assoc]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 30 ∣ 2*280912014435) _) _
      have dv := (Nat.dvd_add_right right).mp left
      clear he h left right
      omega
    exact excludeThirty hx hxy hu (thirty ▸ he)
  · have large := Nat.mul_le_mul_right y hx
    norm_num
    nlinarith only [large, he, hxy, hx]

end W2473
namespace W2473

private theorem digit {M x e : ℕ} (hx : 0<x) (hm : 32*x+62 ≤ M)
    (hl : 31≤e) (hh : e+31≤M+x*280889447325) :
    ∃ a b : ℕ, (31 ≤ a ∧ a+31 ≤ M) ∧
    (b=0 ∨ (31≤b ∧ b+31≤280889447325) ∨ b=280889447325) ∧ e=a+x*b := by
  by_cases h : e+31≤M
  · exact ⟨e,0,⟨hl,h⟩,Or.inl rfl,by simp⟩
  by_cases g : x*280889447325+31 ≤ e
  · exact ⟨e-x*280889447325,280889447325,by omega,by omega,by omega⟩
  let b := min ((e-31)/x) 280889447294
  have lo : 31 ≤ b := le_min ((Nat.le_div_iff_mul_le hx).mpr (by omega)) (by decide)
  have hi : b ≤ 280889447294 := min_le_right _ _
  have le : x*b ≤ e-31 := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hx).mp (min_le_left _ _)
  have lb : e ≤ x*b+31*x+31 := by
    rcases min_choice ((e-31)/x) 280889447294 with h1|h1
    · have he := Nat.mod_add_div (e-31) x
      have hmod := Nat.mod_lt (e-31) hx
      unfold b
      rw [h1]
      omega
    · unfold b
      rw [h1]
      omega
  exact ⟨e-x*b,b,by omega,by omega,by omega⟩

theorem digits {x y e : ℕ} (hx : 0<x) (hxy : x<y) (hy : y ≤ 200000)
    (hl : 31≤e) (hh : e+31≤280889447325*(1+x+y)) :
    ∃ a b c : ℕ, (a=0 ∨ (31≤a ∧ a+31≤280889447325) ∨ a=280889447325) ∧
      (b=0 ∨ (31≤b ∧ b+31≤280889447325) ∨ b=280889447325) ∧
      (c=0 ∨ (31≤c ∧ c+31≤280889447325) ∨ c=280889447325) ∧ e=a+x*b+y*c := by
  obtain ⟨d,c,hd,hc,ec⟩ := digit (M:=280889447325+x*280889447325) (hx.trans hxy)
    (by omega) hl (by omega)
  obtain ⟨a,b,ha,hb,eb⟩ := digit (M:=280889447325) hx (by omega) hd.1 hd.2
  exact ⟨a,b,c,Or.inr (Or.inl ha),hb,hc,by rw [ec, eb]⟩
end W2473

namespace W2473

private theorem baseCoprimeTail {p : ℕ} (hp : 2475 ≤ p) (pp : p.Prime) :
    Nat.Coprime 280912014435 p := by
  have aux (d : ℕ) (hd : 0 < d) (hl : d ≤ 2473) : Nat.Coprime d p :=
    (Nat.coprime_of_lt_prime hd.ne' (by omega) pp).symm
  rw [show (280912014435 : ℕ) = 3*5*13*19*23*31*43*2473 by decide]
  repeat' first | apply Nat.Coprime.mul_left | exact aux _ (by decide) (by decide)

private theorem appendScaled {m d p a b : ℕ} (hm : 0 < m) (hd : d ∣ m)
    (hp : p.Prime) (cop : m.Coprime p)
    (ha : ∃ s : Finset ℕ, s ⊆ m.properDivisors ∧ ∑ i ∈ s, i = a)
    (hb : ∃ t : Finset ℕ, t ⊆ d.properDivisors ∧ ∑ i ∈ t, i = b) :
    ∃ u : Finset ℕ, u ⊆ (m*p).properDivisors ∧ ∑ i ∈ u, i = a + p*b := by
  obtain ⟨s, hs, rfl⟩ := ha
  obtain ⟨t, ht, rfl⟩ := hb
  have apart : Disjoint s (t.image (p * ·)) := by
    apply Finset.disjoint_left.mpr
    intro i his hit
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hit
    exact (hp.coprime_iff_not_dvd.mp cop.symm)
      ((dvd_mul_right p v).trans (Nat.mem_properDivisors.mp (hs his)).1)
  refine ⟨s ∪ t.image (p * ·), ?_, ?_⟩
  · intro i hi
    apply Nat.mem_properDivisors.mpr
    rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨hdiv, lt⟩ := Nat.mem_properDivisors.mp (hs hi)
      exact ⟨hdiv.trans (dvd_mul_right m p), lt.trans_le (Nat.le_mul_of_pos_right m hp.pos)⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hdiv, lt⟩ := Nat.mem_properDivisors.mp (ht hv)
      rw [Nat.mul_comm p v]
      exact ⟨Nat.mul_dvd_mul (hdiv.trans hd) (dvd_refl p),
        Nat.mul_lt_mul_of_pos_right (lt.trans_le (Nat.le_of_dvd hm hd)) hp.pos⟩
  · rw [Finset.sum_union apart, Finset.sum_image, Finset.mul_sum]
    intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left hp.pos he

theorem combine {x y a b c : ℕ} (hx : 2475 ≤ x) (hxy : x < y) (px : x.Prime) (py : y.Prime)
    (ha : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 280912014435 ∧ ∑ i ∈ s, i = a)
    (hb : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 280912014435 ∧ ∑ i ∈ s, i = b)
    (hc : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 280912014435 ∧ ∑ i ∈ s, i = c) :
    ∃ s : Finset ℕ, s ⊆ Nat.properDivisors (280912014435*x*y) ∧
      ∑ i ∈ s, i = a + x*b + y*c := by
  have pos : 0 < (280912014435 : ℕ) := by decide
  have ab := appendScaled pos (dvd_refl _) px (baseCoprimeTail hx px) ha hb
  have cy := (baseCoprimeTail (by omega : 2475 ≤ y) py).mul_left
    (Nat.coprime_of_lt_prime px.ne_zero hxy py).symm
  exact appendScaled (Nat.mul_pos pos px.pos) (dvd_mul_right _ x) py cy ab hc

end W2473

namespace W2473

private def reachable (lim e : ℕ) : Prop :=
  ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 280912014435 ∧
    (∀ i ∈ s, i ≤ lim) ∧ ∑ i ∈ s, i = e

private theorem addDivisor {lim e d : ℕ} (h : reachable lim e) (lt : lim < d)
    (hd : 280912014435 % d = 0) (hs : d < 280912014435) : reachable d (d+e) := by
  obtain ⟨s, sup, bound, sum⟩ := h
  have fresh : d ∉ s := fun h => (not_le.mpr lt) (bound d h)
  refine ⟨insert d s, Finset.insert_subset
    (Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hd, hs⟩) sup, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact le_rfl
    · exact (bound i hi).trans lt.le
  · rw [Finset.sum_insert fresh, sum]

private def validSeed (lim : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (0 < d ∧ d ≤ lim ∧ 280912014435 % d = 0) && validSeed (d-1) ds

private theorem seedSound {lim : ℕ} {ds : List ℕ} (hl : lim ≤ 31)
    (h : validSeed lim ds = true) : reachable lim ds.sum := by
  induction ds generalizing lim with
  | nil => exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  | cons d ds ih =>
    simp only [validSeed, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨pos, le, dvd⟩, rest⟩ := h
    obtain ⟨s, sup, bound, eq⟩ :=
      addDivisor (ih (show d-1 ≤ 31 by omega) rest) (show d-1 < d by omega) dvd (by omega)
    exact ⟨s, sup, fun i hi => (bound i hi).trans le, by rw [List.sum_cons, eq]⟩

private def seeds : List (List ℕ) := [
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [31],
  [31, 1], [19, 13, 1], [31, 3], [31, 3, 1],
  [31, 5], [31, 5, 1], [23, 15], [31, 5, 3],
  [31, 5, 3, 1], [23, 15, 3], [23, 19], [23, 19, 1],
  [31, 13], [31, 13, 1], [31, 15], [31, 15, 1],
  [31, 13, 3, 1], [31, 15, 3], [31, 19], [31, 19, 1],
  [31, 15, 5, 1], [31, 19, 3], [31, 23], [31, 23, 1],
  [31, 19, 5, 1], [31, 23, 3], [31, 23, 3, 1], [31, 23, 5],
  [31, 23, 5, 1], [23, 19, 15, 3, 1], [31, 23, 5, 3], [31, 23, 5, 3, 1],
  [31, 19, 13, 1], [31, 19, 15], [31, 19, 15, 1], [31, 23, 13],
  [31, 23, 13, 1], [31, 23, 15], [31, 23, 15, 1], [31, 23, 13, 3, 1],
  [31, 23, 15, 3], [31, 23, 19], [31, 23, 19, 1], [31, 23, 15, 5, 1],
  [31, 23, 19, 3], [31, 23, 19, 3, 1], [31, 23, 19, 5], [31, 23, 19, 5, 1],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [], [],
  [], [], [31, 23, 19, 15, 13, 5, 3, 1]]

private def inWindow (t e : ℕ) : Prop :=
  e = 0 ∨ (31 ≤ e ∧ e+31 ≤ t) ∨ e = t

private def covered (lim t : ℕ) : Prop :=
  ∀ e, inWindow t e → reachable lim e

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem initialCover : covered 31 110 := by
  have check : ∀ i : Fin 111, (i.val = 0 ∨ (31 ≤ i.val ∧ i.val+31 ≤ 110) ∨ i.val = 110) →
      let ds := seeds[i.val]?.getD []
      validSeed 31 ds = true ∧ ds.sum = i.val := by decide +kernel
  intro e he
  unfold inWindow at he
  obtain ⟨h, eq⟩ := check ⟨e, by omega⟩ he
  have cert := seedSound (by decide : 31 ≤ 31) h
  rw [eq] at cert
  exact cert

private def grow (lo t : ℕ) : List ℕ → Bool
  | [] => decide (t = 280889447325)
  | d :: ds => decide (lo < d ∧ d < 280912014435 ∧ 280912014435 % d = 0 ∧ d+61 ≤ t) &&
      grow d (d+t) ds

private theorem growSound {lo t : ℕ} {ds : List ℕ} (h : covered lo t)
    (hg : grow lo t ds = true) : ∃ lim, covered lim 280889447325 := by
  induction ds generalizing lo t with
  | nil =>
    simp only [grow, decide_eq_true_eq] at hg
    exact ⟨lo, hg ▸ h⟩
  | cons d ds ih =>
    simp only [grow, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨lt, small, dvd, gap⟩, rest⟩ := hg
    refine ih (lo := d) (t := d+t) ?_ rest
    intro e he
    unfold inWindow at he
    by_cases low : e+31 ≤ t
    · obtain ⟨s, sup, bound, eq⟩ := h e (by unfold inWindow; omega)
      exact ⟨s, sup, fun i hi => (bound i hi).trans lt.le, eq⟩
    · have sub := h (e-d) (by unfold inWindow; omega)
      have ext := addDivisor sub lt dvd small
      rwa [Nat.add_sub_of_le (show d ≤ e by omega)] at ext

private def tailDivisors : List ℕ := [
  39, 43, 57, 65, 69, 93, 95, 115, 129,
  155, 195, 215, 247, 285, 299, 345, 403, 437,
  465, 559, 589, 645, 713, 741, 817, 897, 989,
  1209, 1235, 1311, 1333, 1495, 1677, 1767, 2015, 2139,
  2185, 2451, 2473, 2795, 2945, 2967, 3565, 3705, 3999,
  4085, 4485, 4945, 5681, 6045, 6555, 6665, 7419, 7657,
  8385, 8835, 9269, 10621, 10695, 12255, 12365, 12857, 13547,
  14835, 17043, 17329, 18791, 19995, 22971, 25327, 27807, 28405,
  30659, 31863, 32149, 37095, 38285, 38571, 40641, 46345, 46987,
  51987, 53105, 56373, 56879, 64285, 67735, 75981, 76663, 85215,
  86645, 91977, 93955, 96447, 106339, 114855, 126635, 139035, 140961,
  153295, 159315, 160745, 170637, 176111, 192855, 203205, 229989, 234935,
  244283, 259935, 281865, 284395, 319017, 329251, 379905, 383315, 398567,
  459885, 482235, 528333, 531695, 582521, 610831, 704805, 732849, 739427,
  853185, 880555, 987753, 996619, 1080701, 1149945, 1195701, 1221415, 1382407,
  1456597, 1595085, 1646255, 1747563, 1763249, 1832493, 1992835, 2020441, 2218281,
  2445797, 2641665, 2912605, 2989857, 3054155, 3242103, 3296509, 3664245, 3697135,
  4147221, 4369791, 4938765, 4983095, 5289747, 5403505, 5978505, 6061323, 6912035,
  7282985, 7337391, 7572773, 8737815, 8816245, 9162465, 9889527, 10102205, 11091405,
  12228985, 14049113, 14949285, 16210515, 16482545, 18935761, 20736105, 21848955, 22718319,
  22922237, 26265733, 26448735, 30306615, 31795361, 33501731, 36686955, 37863865, 42147339,
  42854617, 46470143, 49447635, 56807283, 62633671, 68766711, 70245565, 75819707, 78797199,
  94678805, 95386083, 100505193, 113591595, 114611185, 128563851, 131328665, 139410429, 158976805,
  167508655, 187901013, 210736695, 214273085, 227459121, 232350715, 284036415, 313168355, 343833555,
  379098535, 393985995, 435522503, 476930415, 502525965, 604111859, 642819255, 697052145, 814237723,
  939505065, 985656191, 1137295605, 1306567509, 1440574433, 1812335577, 2177612515, 2442713169, 2956968573,
  3020559295, 4071188615, 4321723299, 4928280955, 6532837545, 7202872165, 9061677885, 12213565845, 14784842865,
  18727467629, 21608616495, 56182402887, 93637338145]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem baseCover (e : ℕ) (h : e=0 ∨ (31≤e ∧ e+31≤280889447325) ∨ e=280889447325) :
    ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 280912014435 ∧ ∑ i ∈ s, i = e := by
  obtain ⟨_, all⟩ := growSound initialCover
    (by decide +kernel : grow 31 110 tailDivisors = true)
  obtain ⟨s, sup, _, eq⟩ := all e h
  exact ⟨s, sup, eq⟩

end W2473

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro xs ys h _ n hn hw hdef
  obtain ⟨x,y,hx,hxy,px,py,dvd,big⟩ := W2473.extract xs ys h
  have le : 280912014435*x*y ≤ n := Nat.le_of_dvd hw.1.pos dvd
  have lt : 280912014435*x < n := by
    have hp : 0 < 280912014435*x := Nat.mul_pos (by decide) px.pos
    apply lt_of_lt_of_le _ le
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (show 1 < y by omega) hp
  have lo := W2473.lower hx px (hdef _ (Nat.mem_properDivisors.mpr ⟨(dvd_mul_right _ y).trans dvd,lt⟩))
  have low := Nat.mul_le_mul_right y (Nat.mul_le_mul_left 280912014435 lo)
  have top := le.trans_lt hn
  have hy : y ≤ 200000 := by omega
  have eq : n=280912014435*x*y := by
    by_contra ne
    have limit : 23*(280912014435*x*y) ≤ n := big ne
    omega
  rw [eq] at hw
  let N := 280912014435*x*y
  let E := (∑ d ∈ N.properDivisors, d) - N
  have ab : N < ∑ d ∈ N.properDivisors, d := hw.1
  have ep : 0 < E := Nat.sub_pos_of_lt ab
  have ss := W2473.sigmaAll hx hxy px py
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at ss
  have he : 561801461760*(x+1)*(y+1) = 2*N+E := by
    rw [← ss]
    change (∑ d ∈ N.properDivisors, d)+N = _
    unfold E
    omega
  obtain ⟨l,u⟩ := W2473.excess lo hxy top ep he
  obtain ⟨a,b,c,ha,hb,hc,e⟩ := W2473.digits px.pos hxy hy l u
  obtain ⟨s,sub,sum⟩ := W2473.combine hx hxy px py (W2473.baseCover a ha)
    (W2473.baseCover b hb) (W2473.baseCover c hc)
  rw [← e] at sum
  apply hw.2
  refine ⟨hw.1.pos, N.properDivisors \ s, Finset.sdiff_subset, ?_⟩
  have tot := Finset.sum_sdiff (f := fun d : ℕ => d) sub
  rw [sum] at tot
  change (∑ d ∈ N.properDivisors \ s, d) = N
  change (∑ d ∈ N.properDivisors \ s, d) + E = ∑ d ∈ N.properDivisors, d at tot
  unfold E at tot
  omega
