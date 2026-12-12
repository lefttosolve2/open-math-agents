import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H1.R1.H3.R1.H3: hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H1.R1.H3.R1
-- Credit: @Smart-turtle
-- H3 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, true), (31, 1, true), (43, 1, true), (2903, 1, false)] 2905 2 (10 ^ 21) ∧     closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, true), (31, 1, true), (43, 1, true), (2927, 1, false)] 2929 2 (10 ^ 21) ∧     closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, true), (31, 1, true), (43, 1, true), (2953, 1, false)] 2955 2 (10 ^ 21)


namespace W2903

private def Scaled (d n : ℕ) := ∃ k : ℕ, n = d * k ∧ (k = 1 ∨ 43 ≤ k)

private theorem scaledMul {a b x y : ℕ} (ha : Scaled a x) (hb : Scaled b y) :
    Scaled (a*b) (x*y) := by
  obtain ⟨r, rfl, hr⟩ := ha
  obtain ⟨s, rfl, hs⟩ := hb
  refine ⟨r*s, Nat.mul_mul_mul_comm _ _ _ _, ?_⟩
  rcases hr with rfl | hr
  · simpa only [one_mul] using hs
  · exact Or.inr (hr.trans (Nat.le_mul_of_pos_right r (by omega)))

private theorem scaledPow {p e f : ℕ} (h : e ≤ f) (hc : e = f ∨ 43 ≤ p) :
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
    (hc : ∀ s ∈ slots, s.2.2 = true ∨ 43 ≤ s.1) :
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
          (43,1,true),(2903,1,false)] : List (ℕ × ℕ × Bool)) xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 2905) ∧ ys.length = 2) :
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    ∃ x y : ℕ, 2905 ≤ x ∧ x < y ∧ x.Prime ∧ y.Prime ∧ 329756400285*x*y ∣ n ∧
      (n ≠ 329756400285*x*y → 43*(329756400285*x*y) ≤ n) := by
  obtain ⟨hx, hy, len⟩ := h
  obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp len
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨start, _, px, _, ex, xy, _, py, _, ey, _⟩ := hy
  have base : Scaled 329756400285 (xs.map fun (p,e) => p ^ e).prod :=
    slotsScale hx (by decide)
  have sx : Scaled x.1 (x.1^x.2) := by
    simpa only [pow_one] using scaledPow (show 1 ≤ x.2 from ex) (Or.inr (show 43 ≤ x.1 by omega))
  have sy : Scaled y.1 (y.1^y.2) := by
    simpa only [pow_one] using scaledPow (show 1 ≤ y.2 from ey) (Or.inr (show 43 ≤ y.1 by omega))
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
  · rw [mul_comm 43]
    exact Nat.mul_le_mul_left _ hk

end W2903

namespace W2903

open ArithmeticFunction

private theorem sigmaPrime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_properDivisors_eq_one_iff_prime.mpr hp, Nat.add_comm]

private theorem sigmaBase : sigma 1 329756400285 = 659446824960 := by
  rw [show (329756400285 : ℕ) = 3*5*13*19*23*31*43*2903 by decide,
    isMultiplicative_sigma.map_mul_of_coprime
      (show Nat.Coprime (3*5*13*19*23*31*43) 2903 by decide),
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
    sigmaPrime (by norm_num : Nat.Prime 2903)]
  decide +kernel

private theorem coprimeBase {p : ℕ} (hp : 2905 ≤ p) (pp : p.Prime) :
    Nat.Coprime 329756400285 p := by
  have aux (d : ℕ) (hd : 0 < d) (hl : d ≤ 2903) : Nat.Coprime d p :=
    (Nat.coprime_of_lt_prime hd.ne' (by omega) pp).symm
  rw [show (329756400285 : ℕ) = 3*5*13*19*23*31*43*2903 by decide]
  repeat' first | apply Nat.Coprime.mul_left | exact aux _ (by decide) (by decide)

private theorem sigmaOne {x : ℕ} (hx : 2905 ≤ x) (px : x.Prime) :
    sigma 1 (329756400285*x) = 659446824960*(x+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (coprimeBase hx px),
    sigmaBase, sigmaPrime px]

theorem lower {x : ℕ} (hx : 2905 ≤ x) (px : x.Prime) (hd : (329756400285*x).Deficient) :
    10007 ≤ x := by
  have hs := sigmaOne hx px
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
  unfold Nat.Deficient at hd
  have lowerBound : 9996 ≤ x := by omega
  by_contra! small
  rcases (show x = 9996 ∨ x = 9997 ∨ x = 9998 ∨ x = 9999 ∨ x = 10000 ∨ x = 10001 ∨ x = 10002 ∨ x = 10003 ∨ x = 10004 ∨ x = 10005 ∨ x = 10006 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at px

theorem nextLower {x y : ℕ} (lo : 10007 ≤ x) (hxy : x < y) (py : y.Prime) :
    10009 ≤ y := by
  by_contra! small
  have eq : y = 10008 := by omega
  rw [eq] at py
  norm_num at py

theorem sigmaAll {x y : ℕ} (hx : 2905 ≤ x) (hxy : x < y) (px : x.Prime) (py : y.Prime) :
    sigma 1 (329756400285*x*y) = 659446824960*(x+1)*(y+1) := by
  have cy := (coprimeBase (by omega : 2905 ≤ y) py).mul_left
    (Nat.coprime_of_lt_prime px.ne_zero hxy py).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime cy, sigmaOne hx px, sigmaPrime py]

end W2903

namespace W2903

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

-- If the excess is 30 then (2199187*x - 21981560832) divides the constant below.
private def admissible (x : ℕ) : Bool :=
  483237358173735776621 % (2199187*x - 21981560832) != 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem checked :
    scan 100 (fun i => scan 100 (fun j => admissible (10007 + (100*i+j)))) = true := by
  decide +kernel

private theorem excludeThirty {x y : ℕ} (hx : 10007 ≤ x) (hy : x < y)
    (hu : x < 19991)
    (eq : 659446824960*(x+1)*(y+1) = 2*(329756400285*x*y)+30) : False := by
  let a := 2199187*x - 21981560832
  let b := 2199187*y - 21981560832
  have lo : 21981560832 ≤ 2199187*x :=
    le_trans (by decide : 21981560832 ≤ 2199187*10007) (Nat.mul_le_mul_left _ hx)
  have ha : a + 21981560832 = 2199187*x := Nat.sub_add_cancel lo
  have hb : b + 21981560832 = 2199187*y :=
    Nat.sub_add_cancel (lo.trans (Nat.mul_le_mul_left _ hy.le))
  have key : 483237358173735776621 = a*b := by
    have e := congrArg₂ (· * ·) ha hb
    nlinarith only [ha, hb, e, eq]
  have test := scan_ok (scan_ok checked (show (x-10007)/100 < 100 by omega))
    (show (x-10007)%100 < 100 by omega)
  rw [show 10007 + (100*((x-10007)/100)+(x-10007)%100) = x by omega] at test
  have bad : 483237358173735776621 % a = 0 := Nat.mod_eq_zero_of_dvd ⟨b,key⟩
  change (483237358173735776621 % a != 0) = true at test
  simp [bad] at test

theorem excess {x y E : ℕ} (hx : 10007 ≤ x) (hxy : x<y) (hy : 10009 ≤ y) (_h : 329756400285*x*y < 10^21)
    (ep : 0<E) (he : 659446824960*(x+1)*(y+1)=2*(329756400285*x*y)+E) :
    31 ≤ E ∧ E+31 ≤ (659446824960-329756400285)*(1+x+y) := by
  constructor
  · have hu : x < 19991 := by
      by_contra! high
      have low := Nat.mul_le_mul_right y high
      have succ : x+1 ≤ y := hxy
      nlinarith only [low, succ, he, ep]
    by_contra! small
    have thirty : E = 30 := by
      have left : 30 ∣ 659446824960*(x+1)*(y+1) :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 30 ∣ 659446824960) _) _
      rw [he] at left
      have right : 30 ∣ 2*(329756400285*x*y) := by
        rw [← mul_assoc, ← mul_assoc]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 30 ∣ 2*329756400285) _) _
      have dv := (Nat.dvd_add_right right).mp left
      clear he left right
      omega
    exact excludeThirty hx hxy hu (thirty ▸ he)
  · have large := Nat.mul_le_mul_right (y-10009) hx
    have bound : 10007*y + x*10009 ≤ x*y + 10007*10009 := by
      have expand := congrArg (x * ·) (Nat.sub_add_cancel hy)
      have expand' := congrArg (10007 * ·) (Nat.sub_add_cancel hy)
      nlinarith only [large, expand, expand']
    norm_num
    nlinarith only [bound, he, hx, hy]

end W2903
namespace W2903

private theorem digit {M x e : ℕ} (hx : 0<x) (hm : 32*x+62 ≤ M)
    (hl : 31≤e) (hh : e+31≤M+x*329690424675) :
    ∃ a b : ℕ, (31 ≤ a ∧ a+31 ≤ M) ∧
    (b=0 ∨ (31≤b ∧ b+31≤329690424675) ∨ b=329690424675) ∧ e=a+x*b := by
  by_cases h : e+31≤M
  · exact ⟨e,0,⟨hl,h⟩,Or.inl rfl,by simp⟩
  by_cases g : x*329690424675+31 ≤ e
  · exact ⟨e-x*329690424675,329690424675,by omega,by omega,by omega⟩
  let b := min ((e-31)/x) 329690424644
  have lo : 31 ≤ b := le_min ((Nat.le_div_iff_mul_le hx).mpr (by omega)) (by decide)
  have hi : b ≤ 329690424644 := min_le_right _ _
  have le : x*b ≤ e-31 := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hx).mp (min_le_left _ _)
  have lb : e ≤ x*b+31*x+31 := by
    rcases min_choice ((e-31)/x) 329690424644 with h1|h1
    · have he := Nat.mod_add_div (e-31) x
      have hmod := Nat.mod_lt (e-31) hx
      unfold b
      rw [h1]
      omega
    · unfold b
      rw [h1]
      omega
  exact ⟨e-x*b,b,by omega,by omega,by omega⟩

theorem digits {x y e : ℕ} (hx : 0<x) (hxy : x<y) (hy : y ≤ 400000)
    (hl : 31≤e) (hh : e+31≤329690424675*(1+x+y)) :
    ∃ a b c : ℕ, (a=0 ∨ (31≤a ∧ a+31≤329690424675) ∨ a=329690424675) ∧
      (b=0 ∨ (31≤b ∧ b+31≤329690424675) ∨ b=329690424675) ∧
      (c=0 ∨ (31≤c ∧ c+31≤329690424675) ∨ c=329690424675) ∧ e=a+x*b+y*c := by
  obtain ⟨d,c,hd,hc,ec⟩ := digit (M:=329690424675+x*329690424675) (hx.trans hxy)
    (by omega) hl (by omega)
  obtain ⟨a,b,ha,hb,eb⟩ := digit (M:=329690424675) hx (by omega) hd.1 hd.2
  exact ⟨a,b,c,Or.inr (Or.inl ha),hb,hc,by rw [ec, eb]⟩
end W2903

namespace W2903

private theorem baseCoprimeTail {p : ℕ} (hp : 2905 ≤ p) (pp : p.Prime) :
    Nat.Coprime 329756400285 p := by
  have aux (d : ℕ) (hd : 0 < d) (hl : d ≤ 2903) : Nat.Coprime d p :=
    (Nat.coprime_of_lt_prime hd.ne' (by omega) pp).symm
  rw [show (329756400285 : ℕ) = 3*5*13*19*23*31*43*2903 by decide]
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

theorem combine {x y a b c : ℕ} (hx : 2905 ≤ x) (hxy : x < y) (px : x.Prime) (py : y.Prime)
    (ha : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 329756400285 ∧ ∑ i ∈ s, i = a)
    (hb : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 329756400285 ∧ ∑ i ∈ s, i = b)
    (hc : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 329756400285 ∧ ∑ i ∈ s, i = c) :
    ∃ s : Finset ℕ, s ⊆ Nat.properDivisors (329756400285*x*y) ∧
      ∑ i ∈ s, i = a + x*b + y*c := by
  have pos : 0 < (329756400285 : ℕ) := by decide
  have ab := appendScaled pos (dvd_refl _) px (baseCoprimeTail hx px) ha hb
  have cy := (baseCoprimeTail (by omega : 2905 ≤ y) py).mul_left
    (Nat.coprime_of_lt_prime px.ne_zero hxy py).symm
  exact appendScaled (Nat.mul_pos pos px.pos) (dvd_mul_right _ x) py cy ab hc

end W2903

namespace W2903

private def reachable (lim e : ℕ) : Prop :=
  ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 329756400285 ∧
    (∀ i ∈ s, i ≤ lim) ∧ ∑ i ∈ s, i = e

private theorem addDivisor {lim e d : ℕ} (h : reachable lim e) (lt : lim < d)
    (hd : 329756400285 % d = 0) (hs : d < 329756400285) : reachable d (d+e) := by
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
  | d :: ds => decide (0 < d ∧ d ≤ lim ∧ 329756400285 % d = 0) && validSeed (d-1) ds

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
  | [] => decide (t = 329690424675)
  | d :: ds => decide (lo < d ∧ d < 329756400285 ∧ 329756400285 % d = 0 ∧ d+61 ≤ t) &&
      grow d (d+t) ds

private theorem growSound {lo t : ℕ} {ds : List ℕ} (h : covered lo t)
    (hg : grow lo t ds = true) : ∃ lim, covered lim 329690424675 := by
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
  2185, 2451, 2795, 2903, 2945, 2967, 3565, 3705, 3999,
  4085, 4485, 4945, 5681, 6045, 6555, 6665, 7657, 8385,
  8709, 8835, 9269, 10621, 10695, 12255, 12857, 13547, 14515,
  14835, 17043, 17329, 18791, 19995, 22971, 25327, 27807, 28405,
  30659, 31863, 37739, 38285, 38571, 40641, 43545, 46345, 51987,
  53105, 55157, 56373, 64285, 66769, 67735, 75981, 85215, 86645,
  89993, 91977, 93955, 113217, 114855, 124829, 126635, 139035, 153295,
  159315, 165471, 176111, 188695, 192855, 200307, 203205, 244283, 259935,
  269979, 275785, 281865, 329251, 333845, 374487, 379905, 398567, 449965,
  459885, 528333, 566085, 582521, 624145, 717041, 732849, 827355, 867997,
  880555, 987753, 1001535, 1169909, 1195701, 1221415, 1268611, 1349895, 1622777,
  1646255, 1709867, 1747563, 1872435, 1992835, 2069839, 2151123, 2371751, 2603991,
  2641665, 2871067, 2912605, 3509727, 3585205, 3664245, 3805833, 3869699, 4339985,
  4868331, 4938765, 5129601, 5849545, 5978505, 6209517, 6343055, 7115253, 7572773,
  8113885, 8549335, 8613201, 8737815, 10349195, 10755615, 11609097, 11858755, 13019955,
  14355335, 16491943, 17548635, 19029165, 19348495, 22228271, 22718319, 24341655, 25648005,
  26907907, 30832763, 31047585, 35576265, 37323871, 37863865, 39326941, 43066005, 49475829,
  50306087, 54550273, 58045485, 66684813, 73524281, 80723721, 82459715, 89003077, 92498289,
  111141355, 111971613, 113591595, 117980823, 134539535, 150918261, 154163815, 163650819, 186619355,
  196634705, 220572843, 247379145, 251530435, 267009231, 272751365, 333424065, 367621405, 403618605,
  445015385, 462491445, 511250233, 559858065, 589904115, 709153549, 754591305, 818254095, 955815653,
  1102864215, 1157040001, 1335046155, 1533750699, 1691058463, 2127460647, 2556251165, 2867446959, 3471120003,
  3545767745, 4779078265, 5073175389, 5785200005, 7668753495, 8455292315, 10637303235, 14337234795, 17355600015,
  21983760019, 25365876945, 65951280057, 109918800095]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem baseCover (e : ℕ) (h : e=0 ∨ (31≤e ∧ e+31≤329690424675) ∨ e=329690424675) :
    ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 329756400285 ∧ ∑ i ∈ s, i = e := by
  obtain ⟨_, all⟩ := growSound initialCover
    (by decide +kernel : grow 31 110 tailDivisors = true)
  obtain ⟨s, sup, _, eq⟩ := all e h
  exact ⟨s, sup, eq⟩

end W2903

namespace W2927

private def Scaled (d n : ℕ) := ∃ k : ℕ, n = d * k ∧ (k = 1 ∨ 43 ≤ k)

private theorem scaledMul {a b x y : ℕ} (ha : Scaled a x) (hb : Scaled b y) :
    Scaled (a*b) (x*y) := by
  obtain ⟨r, rfl, hr⟩ := ha
  obtain ⟨s, rfl, hs⟩ := hb
  refine ⟨r*s, Nat.mul_mul_mul_comm _ _ _ _, ?_⟩
  rcases hr with rfl | hr
  · simpa only [one_mul] using hs
  · exact Or.inr (hr.trans (Nat.le_mul_of_pos_right r (by omega)))

private theorem scaledPow {p e f : ℕ} (h : e ≤ f) (hc : e = f ∨ 43 ≤ p) :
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
    (hc : ∀ s ∈ slots, s.2.2 = true ∨ 43 ≤ s.1) :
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
          (43,1,true),(2927,1,false)] : List (ℕ × ℕ × Bool)) xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 2929) ∧ ys.length = 2) :
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    ∃ x y : ℕ, 2929 ≤ x ∧ x < y ∧ x.Prime ∧ y.Prime ∧ 332482598565*x*y ∣ n ∧
      (n ≠ 332482598565*x*y → 43*(332482598565*x*y) ≤ n) := by
  obtain ⟨hx, hy, len⟩ := h
  obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp len
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨start, _, px, _, ex, xy, _, py, _, ey, _⟩ := hy
  have base : Scaled 332482598565 (xs.map fun (p,e) => p ^ e).prod :=
    slotsScale hx (by decide)
  have sx : Scaled x.1 (x.1^x.2) := by
    simpa only [pow_one] using scaledPow (show 1 ≤ x.2 from ex) (Or.inr (show 43 ≤ x.1 by omega))
  have sy : Scaled y.1 (y.1^y.2) := by
    simpa only [pow_one] using scaledPow (show 1 ≤ y.2 from ey) (Or.inr (show 43 ≤ y.1 by omega))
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
  · rw [mul_comm 43]
    exact Nat.mul_le_mul_left _ hk

end W2927

namespace W2927

open ArithmeticFunction

private theorem sigmaPrime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_properDivisors_eq_one_iff_prime.mpr hp, Nat.add_comm]

private theorem sigmaBase : sigma 1 332482598565 = 664896798720 := by
  rw [show (332482598565 : ℕ) = 3*5*13*19*23*31*43*2927 by decide,
    isMultiplicative_sigma.map_mul_of_coprime
      (show Nat.Coprime (3*5*13*19*23*31*43) 2927 by decide),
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
    sigmaPrime (by norm_num : Nat.Prime 2927)]
  decide +kernel

private theorem coprimeBase {p : ℕ} (hp : 2929 ≤ p) (pp : p.Prime) :
    Nat.Coprime 332482598565 p := by
  have aux (d : ℕ) (hd : 0 < d) (hl : d ≤ 2927) : Nat.Coprime d p :=
    (Nat.coprime_of_lt_prime hd.ne' (by omega) pp).symm
  rw [show (332482598565 : ℕ) = 3*5*13*19*23*31*43*2927 by decide]
  repeat' first | apply Nat.Coprime.mul_left | exact aux _ (by decide) (by decide)

private theorem sigmaOne {x : ℕ} (hx : 2929 ≤ x) (px : x.Prime) :
    sigma 1 (332482598565*x) = 664896798720*(x+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (coprimeBase hx px),
    sigmaBase, sigmaPrime px]

theorem lower {x : ℕ} (hx : 2929 ≤ x) (px : x.Prime) (hd : (332482598565*x).Deficient) :
    9721 ≤ x := by
  have hs := sigmaOne hx px
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
  unfold Nat.Deficient at hd
  omega

theorem nextLower {x y : ℕ} (lo : 9721 ≤ x) (hxy : x < y) (py : y.Prime) :
    9733 ≤ y := by
  have lowerBound : 9722 ≤ y := by omega
  by_contra! small
  rcases (show y = 9722 ∨ y = 9723 ∨ y = 9724 ∨ y = 9725 ∨ y = 9726 ∨ y = 9727 ∨ y = 9728 ∨ y = 9729 ∨ y = 9730 ∨ y = 9731 ∨ y = 9732 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at py

theorem sigmaAll {x y : ℕ} (hx : 2929 ≤ x) (hxy : x < y) (px : x.Prime) (py : y.Prime) :
    sigma 1 (332482598565*x*y) = 664896798720*(x+1)*(y+1) := by
  have cy := (coprimeBase (by omega : 2929 ≤ y) py).mul_left
    (Nat.coprime_of_lt_prime px.ne_zero hxy py).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime cy, sigmaOne hx px, sigmaPrime py]

end W2927

namespace W2927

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

-- If the excess is 30 then (2279947*x - 22163226624) divides the constant below.
private def admissible (x : ℕ) : Bool :=
  491259145368831866357 % (2279947*x - 22163226624) != 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem checked :
    scan 99 (fun i => scan 99 (fun j => admissible (9721 + (99*i+j)))) = true := by
  decide +kernel

private theorem excludeThirty {x y : ℕ} (hx : 9721 ≤ x) (hy : x < y)
    (hu : x < 19442)
    (eq : 664896798720*(x+1)*(y+1) = 2*(332482598565*x*y)+30) : False := by
  let a := 2279947*x - 22163226624
  let b := 2279947*y - 22163226624
  have lo : 22163226624 ≤ 2279947*x :=
    le_trans (by decide : 22163226624 ≤ 2279947*9721) (Nat.mul_le_mul_left _ hx)
  have ha : a + 22163226624 = 2279947*x := Nat.sub_add_cancel lo
  have hb : b + 22163226624 = 2279947*y :=
    Nat.sub_add_cancel (lo.trans (Nat.mul_le_mul_left _ hy.le))
  have key : 491259145368831866357 = a*b := by
    have e := congrArg₂ (· * ·) ha hb
    nlinarith only [ha, hb, e, eq]
  have test := scan_ok (scan_ok checked (show (x-9721)/99 < 99 by omega))
    (show (x-9721)%99 < 99 by omega)
  rw [show 9721 + (99*((x-9721)/99)+(x-9721)%99) = x by omega] at test
  have bad : 491259145368831866357 % a = 0 := Nat.mod_eq_zero_of_dvd ⟨b,key⟩
  change (491259145368831866357 % a != 0) = true at test
  simp [bad] at test

theorem excess {x y E : ℕ} (hx : 9721 ≤ x) (hxy : x<y) (hy : 9733 ≤ y) (_h : 332482598565*x*y < 10^21)
    (ep : 0<E) (he : 664896798720*(x+1)*(y+1)=2*(332482598565*x*y)+E) :
    31 ≤ E ∧ E+31 ≤ (664896798720-332482598565)*(1+x+y) := by
  constructor
  · have hu : x < 19442 := by
      by_contra! high
      have low := Nat.mul_le_mul_right y high
      have succ : x+1 ≤ y := hxy
      nlinarith only [low, succ, he, ep]
    by_contra! small
    have thirty : E = 30 := by
      have left : 30 ∣ 664896798720*(x+1)*(y+1) :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 30 ∣ 664896798720) _) _
      rw [he] at left
      have right : 30 ∣ 2*(332482598565*x*y) := by
        rw [← mul_assoc, ← mul_assoc]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 30 ∣ 2*332482598565) _) _
      have dv := (Nat.dvd_add_right right).mp left
      clear he left right
      omega
    exact excludeThirty hx hxy hu (thirty ▸ he)
  · have large := Nat.mul_le_mul_right (y-9733) hx
    have bound : 9721*y + x*9733 ≤ x*y + 9721*9733 := by
      have expand := congrArg (x * ·) (Nat.sub_add_cancel hy)
      have expand' := congrArg (9721 * ·) (Nat.sub_add_cancel hy)
      nlinarith only [large, expand, expand']
    norm_num
    nlinarith only [bound, he, hx, hy]

end W2927
namespace W2927

private theorem digit {M x e : ℕ} (hx : 0<x) (hm : 32*x+62 ≤ M)
    (hl : 31≤e) (hh : e+31≤M+x*332414200155) :
    ∃ a b : ℕ, (31 ≤ a ∧ a+31 ≤ M) ∧
    (b=0 ∨ (31≤b ∧ b+31≤332414200155) ∨ b=332414200155) ∧ e=a+x*b := by
  by_cases h : e+31≤M
  · exact ⟨e,0,⟨hl,h⟩,Or.inl rfl,by simp⟩
  by_cases g : x*332414200155+31 ≤ e
  · exact ⟨e-x*332414200155,332414200155,by omega,by omega,by omega⟩
  let b := min ((e-31)/x) 332414200124
  have lo : 31 ≤ b := le_min ((Nat.le_div_iff_mul_le hx).mpr (by omega)) (by decide)
  have hi : b ≤ 332414200124 := min_le_right _ _
  have le : x*b ≤ e-31 := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hx).mp (min_le_left _ _)
  have lb : e ≤ x*b+31*x+31 := by
    rcases min_choice ((e-31)/x) 332414200124 with h1|h1
    · have he := Nat.mod_add_div (e-31) x
      have hmod := Nat.mod_lt (e-31) hx
      unfold b
      rw [h1]
      omega
    · unfold b
      rw [h1]
      omega
  exact ⟨e-x*b,b,by omega,by omega,by omega⟩

theorem digits {x y e : ℕ} (hx : 0<x) (hxy : x<y) (hy : y ≤ 400000)
    (hl : 31≤e) (hh : e+31≤332414200155*(1+x+y)) :
    ∃ a b c : ℕ, (a=0 ∨ (31≤a ∧ a+31≤332414200155) ∨ a=332414200155) ∧
      (b=0 ∨ (31≤b ∧ b+31≤332414200155) ∨ b=332414200155) ∧
      (c=0 ∨ (31≤c ∧ c+31≤332414200155) ∨ c=332414200155) ∧ e=a+x*b+y*c := by
  obtain ⟨d,c,hd,hc,ec⟩ := digit (M:=332414200155+x*332414200155) (hx.trans hxy)
    (by omega) hl (by omega)
  obtain ⟨a,b,ha,hb,eb⟩ := digit (M:=332414200155) hx (by omega) hd.1 hd.2
  exact ⟨a,b,c,Or.inr (Or.inl ha),hb,hc,by rw [ec, eb]⟩
end W2927

namespace W2927

private theorem baseCoprimeTail {p : ℕ} (hp : 2929 ≤ p) (pp : p.Prime) :
    Nat.Coprime 332482598565 p := by
  have aux (d : ℕ) (hd : 0 < d) (hl : d ≤ 2927) : Nat.Coprime d p :=
    (Nat.coprime_of_lt_prime hd.ne' (by omega) pp).symm
  rw [show (332482598565 : ℕ) = 3*5*13*19*23*31*43*2927 by decide]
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

theorem combine {x y a b c : ℕ} (hx : 2929 ≤ x) (hxy : x < y) (px : x.Prime) (py : y.Prime)
    (ha : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 332482598565 ∧ ∑ i ∈ s, i = a)
    (hb : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 332482598565 ∧ ∑ i ∈ s, i = b)
    (hc : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 332482598565 ∧ ∑ i ∈ s, i = c) :
    ∃ s : Finset ℕ, s ⊆ Nat.properDivisors (332482598565*x*y) ∧
      ∑ i ∈ s, i = a + x*b + y*c := by
  have pos : 0 < (332482598565 : ℕ) := by decide
  have ab := appendScaled pos (dvd_refl _) px (baseCoprimeTail hx px) ha hb
  have cy := (baseCoprimeTail (by omega : 2929 ≤ y) py).mul_left
    (Nat.coprime_of_lt_prime px.ne_zero hxy py).symm
  exact appendScaled (Nat.mul_pos pos px.pos) (dvd_mul_right _ x) py cy ab hc

end W2927

namespace W2927

private def reachable (lim e : ℕ) : Prop :=
  ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 332482598565 ∧
    (∀ i ∈ s, i ≤ lim) ∧ ∑ i ∈ s, i = e

private theorem addDivisor {lim e d : ℕ} (h : reachable lim e) (lt : lim < d)
    (hd : 332482598565 % d = 0) (hs : d < 332482598565) : reachable d (d+e) := by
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
  | d :: ds => decide (0 < d ∧ d ≤ lim ∧ 332482598565 % d = 0) && validSeed (d-1) ds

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
  | [] => decide (t = 332414200155)
  | d :: ds => decide (lo < d ∧ d < 332482598565 ∧ 332482598565 % d = 0 ∧ d+61 ≤ t) &&
      grow d (d+t) ds

private theorem growSound {lo t : ℕ} {ds : List ℕ} (h : covered lo t)
    (hg : grow lo t ds = true) : ∃ lim, covered lim 332414200155 := by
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
  2185, 2451, 2795, 2927, 2945, 2967, 3565, 3705, 3999,
  4085, 4485, 4945, 5681, 6045, 6555, 6665, 7657, 8385,
  8781, 8835, 9269, 10621, 10695, 12255, 12857, 13547, 14635,
  14835, 17043, 17329, 18791, 19995, 22971, 25327, 27807, 28405,
  30659, 31863, 38051, 38285, 38571, 40641, 43905, 46345, 51987,
  53105, 55613, 56373, 64285, 67321, 67735, 75981, 85215, 86645,
  90737, 91977, 93955, 114153, 114855, 125861, 126635, 139035, 153295,
  159315, 166839, 176111, 190255, 192855, 201963, 203205, 244283, 259935,
  272211, 278065, 281865, 329251, 336605, 377583, 379905, 398567, 453685,
  459885, 528333, 570765, 582521, 629305, 722969, 732849, 834195, 875173,
  880555, 987753, 1009815, 1179581, 1195701, 1221415, 1279099, 1361055, 1636193,
  1646255, 1724003, 1747563, 1887915, 1992835, 2086951, 2168907, 2391359, 2625519,
  2641665, 2894803, 2912605, 3538743, 3614845, 3664245, 3837297, 3901691, 4375865,
  4908579, 4938765, 5172009, 5897905, 5978505, 6260853, 6395495, 7174077, 7572773,
  8180965, 8620015, 8684409, 8737815, 10434755, 10844535, 11705073, 11956795, 13127595,
  14474015, 16628287, 17693715, 19186485, 19508455, 22412039, 22718319, 24542895, 25860045,
  27130363, 31087667, 31304265, 35870385, 37632439, 37863865, 39652069, 43422045, 49884861,
  50721983, 55001257, 58525365, 67236117, 74132129, 81391089, 83141435, 89738893, 93263001,
  112060195, 112897317, 113591595, 118956207, 135651815, 152165949, 155438335, 165003771, 188162195,
  198260345, 222396387, 249424305, 253609915, 269216679, 275006285, 336180585, 370660645, 406955445,
  448694465, 466315005, 515476897, 564486585, 594781035, 715016341, 760829745, 825018855, 963717677,
  1111981935, 1166605609, 1346083395, 1546430691, 1705038967, 2145049023, 2577384485, 2891153031, 3499816827,
  3575081705, 4818588385, 5115116901, 5833028045, 7732153455, 8525194835, 10725245115, 14455765155, 17499084135,
  22165506571, 25575584505, 66496519713, 110827532855]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem baseCover (e : ℕ) (h : e=0 ∨ (31≤e ∧ e+31≤332414200155) ∨ e=332414200155) :
    ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 332482598565 ∧ ∑ i ∈ s, i = e := by
  obtain ⟨_, all⟩ := growSound initialCover
    (by decide +kernel : grow 31 110 tailDivisors = true)
  obtain ⟨s, sup, _, eq⟩ := all e h
  exact ⟨s, sup, eq⟩

end W2927

namespace W2953

private def Scaled (d n : ℕ) := ∃ k : ℕ, n = d * k ∧ (k = 1 ∨ 43 ≤ k)

private theorem scaledMul {a b x y : ℕ} (ha : Scaled a x) (hb : Scaled b y) :
    Scaled (a*b) (x*y) := by
  obtain ⟨r, rfl, hr⟩ := ha
  obtain ⟨s, rfl, hs⟩ := hb
  refine ⟨r*s, Nat.mul_mul_mul_comm _ _ _ _, ?_⟩
  rcases hr with rfl | hr
  · simpa only [one_mul] using hs
  · exact Or.inr (hr.trans (Nat.le_mul_of_pos_right r (by omega)))

private theorem scaledPow {p e f : ℕ} (h : e ≤ f) (hc : e = f ∨ 43 ≤ p) :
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
    (hc : ∀ s ∈ slots, s.2.2 = true ∨ 43 ≤ s.1) :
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
          (43,1,true),(2953,1,false)] : List (ℕ × ℕ × Bool)) xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 2955) ∧ ys.length = 2) :
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    ∃ x y : ℕ, 2955 ≤ x ∧ x < y ∧ x.Prime ∧ y.Prime ∧ 335435980035*x*y ∣ n ∧
      (n ≠ 335435980035*x*y → 43*(335435980035*x*y) ≤ n) := by
  obtain ⟨hx, hy, len⟩ := h
  obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp len
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨start, _, px, _, ex, xy, _, py, _, ey, _⟩ := hy
  have base : Scaled 335435980035 (xs.map fun (p,e) => p ^ e).prod :=
    slotsScale hx (by decide)
  have sx : Scaled x.1 (x.1^x.2) := by
    simpa only [pow_one] using scaledPow (show 1 ≤ x.2 from ex) (Or.inr (show 43 ≤ x.1 by omega))
  have sy : Scaled y.1 (y.1^y.2) := by
    simpa only [pow_one] using scaledPow (show 1 ≤ y.2 from ey) (Or.inr (show 43 ≤ y.1 by omega))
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
  · rw [mul_comm 43]
    exact Nat.mul_le_mul_left _ hk

end W2953

namespace W2953

open ArithmeticFunction

private theorem sigmaPrime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_properDivisors_eq_one_iff_prime.mpr hp, Nat.add_comm]

private theorem sigmaBase : sigma 1 335435980035 = 670800936960 := by
  rw [show (335435980035 : ℕ) = 3*5*13*19*23*31*43*2953 by decide,
    isMultiplicative_sigma.map_mul_of_coprime
      (show Nat.Coprime (3*5*13*19*23*31*43) 2953 by decide),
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
    sigmaPrime (by norm_num : Nat.Prime 2953)]
  decide +kernel

private theorem coprimeBase {p : ℕ} (hp : 2955 ≤ p) (pp : p.Prime) :
    Nat.Coprime 335435980035 p := by
  have aux (d : ℕ) (hd : 0 < d) (hl : d ≤ 2953) : Nat.Coprime d p :=
    (Nat.coprime_of_lt_prime hd.ne' (by omega) pp).symm
  rw [show (335435980035 : ℕ) = 3*5*13*19*23*31*43*2953 by decide]
  repeat' first | apply Nat.Coprime.mul_left | exact aux _ (by decide) (by decide)

private theorem sigmaOne {x : ℕ} (hx : 2955 ≤ x) (px : x.Prime) :
    sigma 1 (335435980035*x) = 670800936960*(x+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (coprimeBase hx px),
    sigmaBase, sigmaPrime px]

theorem lower {x : ℕ} (hx : 2955 ≤ x) (px : x.Prime) (hd : (335435980035*x).Deficient) :
    9461 ≤ x := by
  have hs := sigmaOne hx px
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
  unfold Nat.Deficient at hd
  have lowerBound : 9445 ≤ x := by omega
  by_contra! small
  rcases (show x = 9445 ∨ x = 9446 ∨ x = 9447 ∨ x = 9448 ∨ x = 9449 ∨ x = 9450 ∨ x = 9451 ∨ x = 9452 ∨ x = 9453 ∨ x = 9454 ∨ x = 9455 ∨ x = 9456 ∨ x = 9457 ∨ x = 9458 ∨ x = 9459 ∨ x = 9460 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at px

theorem nextLower {x y : ℕ} (lo : 9461 ≤ x) (hxy : x < y) (py : y.Prime) :
    9463 ≤ y := by
  by_contra! small
  have eq : y = 9462 := by omega
  rw [eq] at py
  norm_num at py

theorem sigmaAll {x y : ℕ} (hx : 2955 ≤ x) (hxy : x < y) (px : x.Prime) (py : y.Prime) :
    sigma 1 (335435980035*x*y) = 670800936960*(x+1)*(y+1) := by
  have cy := (coprimeBase (by omega : 2955 ≤ y) py).mul_left
    (Nat.coprime_of_lt_prime px.ne_zero hxy py).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime cy, sigmaOne hx px, sigmaPrime py]

end W2953

namespace W2953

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

-- If the excess is 30 then (2367437*x - 22360031232) divides the constant below.
private def admissible (x : ℕ) : Bool :=
  500023932661272862771 % (2367437*x - 22360031232) != 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem checked :
    scan 98 (fun i => scan 98 (fun j => admissible (9461 + (98*i+j)))) = true := by
  decide +kernel

private theorem excludeThirty {x y : ℕ} (hx : 9461 ≤ x) (hy : x < y)
    (hu : x < 18890)
    (eq : 670800936960*(x+1)*(y+1) = 2*(335435980035*x*y)+30) : False := by
  let a := 2367437*x - 22360031232
  let b := 2367437*y - 22360031232
  have lo : 22360031232 ≤ 2367437*x :=
    le_trans (by decide : 22360031232 ≤ 2367437*9461) (Nat.mul_le_mul_left _ hx)
  have ha : a + 22360031232 = 2367437*x := Nat.sub_add_cancel lo
  have hb : b + 22360031232 = 2367437*y :=
    Nat.sub_add_cancel (lo.trans (Nat.mul_le_mul_left _ hy.le))
  have key : 500023932661272862771 = a*b := by
    have e := congrArg₂ (· * ·) ha hb
    nlinarith only [ha, hb, e, eq]
  have test := scan_ok (scan_ok checked (show (x-9461)/98 < 98 by omega))
    (show (x-9461)%98 < 98 by omega)
  rw [show 9461 + (98*((x-9461)/98)+(x-9461)%98) = x by omega] at test
  have bad : 500023932661272862771 % a = 0 := Nat.mod_eq_zero_of_dvd ⟨b,key⟩
  change (500023932661272862771 % a != 0) = true at test
  simp [bad] at test

theorem excess {x y E : ℕ} (hx : 9461 ≤ x) (hxy : x<y) (hy : 9463 ≤ y) (_h : 335435980035*x*y < 10^21)
    (ep : 0<E) (he : 670800936960*(x+1)*(y+1)=2*(335435980035*x*y)+E) :
    31 ≤ E ∧ E+31 ≤ (670800936960-335435980035)*(1+x+y) := by
  constructor
  · have hu : x < 18890 := by
      by_contra! high
      have low := Nat.mul_le_mul_right y high
      have succ : x+1 ≤ y := hxy
      nlinarith only [low, succ, he, ep]
    by_contra! small
    have thirty : E = 30 := by
      have left : 30 ∣ 670800936960*(x+1)*(y+1) :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 30 ∣ 670800936960) _) _
      rw [he] at left
      have right : 30 ∣ 2*(335435980035*x*y) := by
        rw [← mul_assoc, ← mul_assoc]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 30 ∣ 2*335435980035) _) _
      have dv := (Nat.dvd_add_right right).mp left
      clear he left right
      omega
    exact excludeThirty hx hxy hu (thirty ▸ he)
  · have large := Nat.mul_le_mul_right (y-9463) hx
    have bound : 9461*y + x*9463 ≤ x*y + 9461*9463 := by
      have expand := congrArg (x * ·) (Nat.sub_add_cancel hy)
      have expand' := congrArg (9461 * ·) (Nat.sub_add_cancel hy)
      nlinarith only [large, expand, expand']
    norm_num
    nlinarith only [bound, he, hx, hy]

end W2953
namespace W2953

private theorem digit {M x e : ℕ} (hx : 0<x) (hm : 32*x+62 ≤ M)
    (hl : 31≤e) (hh : e+31≤M+x*335364956925) :
    ∃ a b : ℕ, (31 ≤ a ∧ a+31 ≤ M) ∧
    (b=0 ∨ (31≤b ∧ b+31≤335364956925) ∨ b=335364956925) ∧ e=a+x*b := by
  by_cases h : e+31≤M
  · exact ⟨e,0,⟨hl,h⟩,Or.inl rfl,by simp⟩
  by_cases g : x*335364956925+31 ≤ e
  · exact ⟨e-x*335364956925,335364956925,by omega,by omega,by omega⟩
  let b := min ((e-31)/x) 335364956894
  have lo : 31 ≤ b := le_min ((Nat.le_div_iff_mul_le hx).mpr (by omega)) (by decide)
  have hi : b ≤ 335364956894 := min_le_right _ _
  have le : x*b ≤ e-31 := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hx).mp (min_le_left _ _)
  have lb : e ≤ x*b+31*x+31 := by
    rcases min_choice ((e-31)/x) 335364956894 with h1|h1
    · have he := Nat.mod_add_div (e-31) x
      have hmod := Nat.mod_lt (e-31) hx
      unfold b
      rw [h1]
      omega
    · unfold b
      rw [h1]
      omega
  exact ⟨e-x*b,b,by omega,by omega,by omega⟩

theorem digits {x y e : ℕ} (hx : 0<x) (hxy : x<y) (hy : y ≤ 400000)
    (hl : 31≤e) (hh : e+31≤335364956925*(1+x+y)) :
    ∃ a b c : ℕ, (a=0 ∨ (31≤a ∧ a+31≤335364956925) ∨ a=335364956925) ∧
      (b=0 ∨ (31≤b ∧ b+31≤335364956925) ∨ b=335364956925) ∧
      (c=0 ∨ (31≤c ∧ c+31≤335364956925) ∨ c=335364956925) ∧ e=a+x*b+y*c := by
  obtain ⟨d,c,hd,hc,ec⟩ := digit (M:=335364956925+x*335364956925) (hx.trans hxy)
    (by omega) hl (by omega)
  obtain ⟨a,b,ha,hb,eb⟩ := digit (M:=335364956925) hx (by omega) hd.1 hd.2
  exact ⟨a,b,c,Or.inr (Or.inl ha),hb,hc,by rw [ec, eb]⟩
end W2953

namespace W2953

private theorem baseCoprimeTail {p : ℕ} (hp : 2955 ≤ p) (pp : p.Prime) :
    Nat.Coprime 335435980035 p := by
  have aux (d : ℕ) (hd : 0 < d) (hl : d ≤ 2953) : Nat.Coprime d p :=
    (Nat.coprime_of_lt_prime hd.ne' (by omega) pp).symm
  rw [show (335435980035 : ℕ) = 3*5*13*19*23*31*43*2953 by decide]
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

theorem combine {x y a b c : ℕ} (hx : 2955 ≤ x) (hxy : x < y) (px : x.Prime) (py : y.Prime)
    (ha : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 335435980035 ∧ ∑ i ∈ s, i = a)
    (hb : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 335435980035 ∧ ∑ i ∈ s, i = b)
    (hc : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 335435980035 ∧ ∑ i ∈ s, i = c) :
    ∃ s : Finset ℕ, s ⊆ Nat.properDivisors (335435980035*x*y) ∧
      ∑ i ∈ s, i = a + x*b + y*c := by
  have pos : 0 < (335435980035 : ℕ) := by decide
  have ab := appendScaled pos (dvd_refl _) px (baseCoprimeTail hx px) ha hb
  have cy := (baseCoprimeTail (by omega : 2955 ≤ y) py).mul_left
    (Nat.coprime_of_lt_prime px.ne_zero hxy py).symm
  exact appendScaled (Nat.mul_pos pos px.pos) (dvd_mul_right _ x) py cy ab hc

end W2953

namespace W2953

private def reachable (lim e : ℕ) : Prop :=
  ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 335435980035 ∧
    (∀ i ∈ s, i ≤ lim) ∧ ∑ i ∈ s, i = e

private theorem addDivisor {lim e d : ℕ} (h : reachable lim e) (lt : lim < d)
    (hd : 335435980035 % d = 0) (hs : d < 335435980035) : reachable d (d+e) := by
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
  | d :: ds => decide (0 < d ∧ d ≤ lim ∧ 335435980035 % d = 0) && validSeed (d-1) ds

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
  | [] => decide (t = 335364956925)
  | d :: ds => decide (lo < d ∧ d < 335435980035 ∧ 335435980035 % d = 0 ∧ d+61 ≤ t) &&
      grow d (d+t) ds

private theorem growSound {lo t : ℕ} {ds : List ℕ} (h : covered lo t)
    (hg : grow lo t ds = true) : ∃ lim, covered lim 335364956925 := by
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
  2185, 2451, 2795, 2945, 2953, 2967, 3565, 3705, 3999,
  4085, 4485, 4945, 5681, 6045, 6555, 6665, 7657, 8385,
  8835, 8859, 9269, 10621, 10695, 12255, 12857, 13547, 14765,
  14835, 17043, 17329, 18791, 19995, 22971, 25327, 27807, 28405,
  30659, 31863, 38285, 38389, 38571, 40641, 44295, 46345, 51987,
  53105, 56107, 56373, 64285, 67735, 67919, 75981, 85215, 86645,
  91543, 91977, 93955, 114855, 115167, 126635, 126979, 139035, 153295,
  159315, 168321, 176111, 191945, 192855, 203205, 203757, 244283, 259935,
  274629, 280535, 281865, 329251, 339595, 379905, 380937, 398567, 457715,
  459885, 528333, 575835, 582521, 634895, 729391, 732849, 841605, 880555,
  882947, 987753, 1018785, 1190059, 1195701, 1221415, 1290461, 1373145, 1646255,
  1650727, 1739317, 1747563, 1904685, 1992835, 2105489, 2188173, 2412601, 2641665,
  2648841, 2912605, 2920517, 3570177, 3646955, 3664245, 3871383, 3936349, 4414735,
  4938765, 4952181, 5217951, 5950295, 5978505, 6316467, 6452305, 7237803, 7572773,
  8253635, 8696585, 8737815, 8761551, 10527445, 10940865, 11809047, 12063005, 13244205,
  14602585, 16775993, 17850885, 19356915, 19681745, 22611121, 22718319, 24760905, 26089755,
  27371357, 31363813, 31582335, 36189015, 37863865, 37966721, 40004291, 43807755, 50327979,
  51172537, 55489823, 59045235, 67833363, 74790631, 82114071, 83879965, 90536027, 94091439,
  113055605, 113591595, 113900163, 120012873, 136856785, 153517611, 156819065, 166469469, 189833605,
  200021455, 224371893, 251639895, 255862685, 271608081, 277449115, 339166815, 373953155, 410570355,
  452680135, 470457195, 520055783, 569500815, 600064365, 721367699, 767588055, 832347345, 972278203,
  1121859465, 1176968351, 1358040405, 1560167349, 1720184513, 2164103097, 2600278915, 2916834609, 3530905053,
  3606838495, 4861391015, 5160553539, 5884841755, 7800836745, 8600922565, 10820515485, 14584173045, 17654525265,
  22362398669, 25802767695, 67087196007, 111811993345]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem baseCover (e : ℕ) (h : e=0 ∨ (31≤e ∧ e+31≤335364956925) ∨ e=335364956925) :
    ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 335435980035 ∧ ∑ i ∈ s, i = e := by
  obtain ⟨_, all⟩ := growSound initialCover
    (by decide +kernel : grow 31 110 tailDivisors = true)
  obtain ⟨s, sup, _, eq⟩ := all e h
  exact ⟨s, sup, eq⟩

end W2953

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro xs ys h _ n hn hw hdef
    obtain ⟨x,y,hx,hxy,px,py,dvd,big⟩ := W2903.extract xs ys h
    have le : 329756400285*x*y ≤ n := Nat.le_of_dvd hw.1.pos dvd
    have lt : 329756400285*x < n := by
      have hp : 0 < 329756400285*x := Nat.mul_pos (by decide) px.pos
      apply lt_of_lt_of_le _ le
      simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (show 1 < y by omega) hp
    have lo := W2903.lower hx px (hdef _ (Nat.mem_properDivisors.mpr ⟨(dvd_mul_right _ y).trans dvd,lt⟩))
    have low := Nat.mul_le_mul_right y (Nat.mul_le_mul_left 329756400285 lo)
    have top := le.trans_lt hn
    have hy : y ≤ 400000 := by omega
    have eq : n=329756400285*x*y := by
      by_contra ne
      have limit : 43*(329756400285*x*y) ≤ n := big ne
      omega
    rw [eq] at hw
    let N := 329756400285*x*y
    let E := (∑ d ∈ N.properDivisors, d) - N
    have ab : N < ∑ d ∈ N.properDivisors, d := hw.1
    have ep : 0 < E := Nat.sub_pos_of_lt ab
    have ss := W2903.sigmaAll hx hxy px py
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at ss
    have he : 659446824960*(x+1)*(y+1) = 2*N+E := by
      rw [← ss]
      change (∑ d ∈ N.properDivisors, d)+N = _
      unfold E
      omega
    obtain ⟨l,u⟩ := W2903.excess lo hxy (W2903.nextLower lo hxy py) top ep he
    obtain ⟨a,b,c,ha,hb,hc,e⟩ := W2903.digits px.pos hxy hy l u
    obtain ⟨s,sub,sum⟩ := W2903.combine hx hxy px py (W2903.baseCover a ha)
      (W2903.baseCover b hb) (W2903.baseCover c hc)
    rw [← e] at sum
    apply hw.2
    refine ⟨hw.1.pos, N.properDivisors \ s, Finset.sdiff_subset, ?_⟩
    have tot := Finset.sum_sdiff (f := fun d : ℕ => d) sub
    rw [sum] at tot
    change (∑ d ∈ N.properDivisors \ s, d) = N
    change (∑ d ∈ N.properDivisors \ s, d) + E = ∑ d ∈ N.properDivisors, d at tot
    unfold E at tot
    omega
  · intro xs ys h _ n hn hw hdef
    obtain ⟨x,y,hx,hxy,px,py,dvd,big⟩ := W2927.extract xs ys h
    have le : 332482598565*x*y ≤ n := Nat.le_of_dvd hw.1.pos dvd
    have lt : 332482598565*x < n := by
      have hp : 0 < 332482598565*x := Nat.mul_pos (by decide) px.pos
      apply lt_of_lt_of_le _ le
      simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (show 1 < y by omega) hp
    have lo := W2927.lower hx px (hdef _ (Nat.mem_properDivisors.mpr ⟨(dvd_mul_right _ y).trans dvd,lt⟩))
    have low := Nat.mul_le_mul_right y (Nat.mul_le_mul_left 332482598565 lo)
    have top := le.trans_lt hn
    have hy : y ≤ 400000 := by omega
    have eq : n=332482598565*x*y := by
      by_contra ne
      have limit : 43*(332482598565*x*y) ≤ n := big ne
      omega
    rw [eq] at hw
    let N := 332482598565*x*y
    let E := (∑ d ∈ N.properDivisors, d) - N
    have ab : N < ∑ d ∈ N.properDivisors, d := hw.1
    have ep : 0 < E := Nat.sub_pos_of_lt ab
    have ss := W2927.sigmaAll hx hxy px py
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at ss
    have he : 664896798720*(x+1)*(y+1) = 2*N+E := by
      rw [← ss]
      change (∑ d ∈ N.properDivisors, d)+N = _
      unfold E
      omega
    obtain ⟨l,u⟩ := W2927.excess lo hxy (W2927.nextLower lo hxy py) top ep he
    obtain ⟨a,b,c,ha,hb,hc,e⟩ := W2927.digits px.pos hxy hy l u
    obtain ⟨s,sub,sum⟩ := W2927.combine hx hxy px py (W2927.baseCover a ha)
      (W2927.baseCover b hb) (W2927.baseCover c hc)
    rw [← e] at sum
    apply hw.2
    refine ⟨hw.1.pos, N.properDivisors \ s, Finset.sdiff_subset, ?_⟩
    have tot := Finset.sum_sdiff (f := fun d : ℕ => d) sub
    rw [sum] at tot
    change (∑ d ∈ N.properDivisors \ s, d) = N
    change (∑ d ∈ N.properDivisors \ s, d) + E = ∑ d ∈ N.properDivisors, d at tot
    unfold E at tot
    omega
  · intro xs ys h _ n hn hw hdef
    obtain ⟨x,y,hx,hxy,px,py,dvd,big⟩ := W2953.extract xs ys h
    have le : 335435980035*x*y ≤ n := Nat.le_of_dvd hw.1.pos dvd
    have lt : 335435980035*x < n := by
      have hp : 0 < 335435980035*x := Nat.mul_pos (by decide) px.pos
      apply lt_of_lt_of_le _ le
      simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (show 1 < y by omega) hp
    have lo := W2953.lower hx px (hdef _ (Nat.mem_properDivisors.mpr ⟨(dvd_mul_right _ y).trans dvd,lt⟩))
    have low := Nat.mul_le_mul_right y (Nat.mul_le_mul_left 335435980035 lo)
    have top := le.trans_lt hn
    have hy : y ≤ 400000 := by omega
    have eq : n=335435980035*x*y := by
      by_contra ne
      have limit : 43*(335435980035*x*y) ≤ n := big ne
      omega
    rw [eq] at hw
    let N := 335435980035*x*y
    let E := (∑ d ∈ N.properDivisors, d) - N
    have ab : N < ∑ d ∈ N.properDivisors, d := hw.1
    have ep : 0 < E := Nat.sub_pos_of_lt ab
    have ss := W2953.sigmaAll hx hxy px py
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at ss
    have he : 670800936960*(x+1)*(y+1) = 2*N+E := by
      rw [← ss]
      change (∑ d ∈ N.properDivisors, d)+N = _
      unfold E
      omega
    obtain ⟨l,u⟩ := W2953.excess lo hxy (W2953.nextLower lo hxy py) top ep he
    obtain ⟨a,b,c,ha,hb,hc,e⟩ := W2953.digits px.pos hxy hy l u
    obtain ⟨s,sub,sum⟩ := W2953.combine hx hxy px py (W2953.baseCover a ha)
      (W2953.baseCover b hb) (W2953.baseCover c hc)
    rw [← e] at sum
    apply hw.2
    refine ⟨hw.1.pos, N.properDivisors \ s, Finset.sdiff_subset, ?_⟩
    have tot := Finset.sum_sdiff (f := fun d : ℕ => d) sub
    rw [sum] at tot
    change (∑ d ∈ N.properDivisors \ s, d) = N
    change (∑ d ∈ N.properDivisors \ s, d) + E = ∑ d ∈ N.properDivisors, d at tot
    unfold E at tot
    omega
