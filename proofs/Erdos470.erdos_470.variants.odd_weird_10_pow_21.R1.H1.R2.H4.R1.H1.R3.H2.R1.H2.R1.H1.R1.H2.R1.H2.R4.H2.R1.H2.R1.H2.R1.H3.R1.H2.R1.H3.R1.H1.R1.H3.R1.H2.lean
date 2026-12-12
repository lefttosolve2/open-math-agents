import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H1.R1.H3.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H1.R1.H3.R1
-- Credit: @Smart-turtle
-- H2 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, true), (31, 1, true), (43, 1, true), (2531, 1, false)] 2533 2 (10 ^ 21) ∧     closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, true), (31, 1, true), (43, 1, true), (2687, 1, false)] 2689 2 (10 ^ 21) ∧     closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, true), (31, 1, true), (43, 1, true), (2693, 1, false)] 2695 2 (10 ^ 21) ∧     closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, true), (31, 1, true), (43, 1, true), (2699, 1, false)] 2701 2 (10 ^ 21)


namespace W2531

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
          (43,1,true),(2531,1,false)] : List (ℕ × ℕ × Bool)) xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 2533) ∧ ys.length = 2) :
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    ∃ x y : ℕ, 2533 ≤ x ∧ x < y ∧ x.Prime ∧ y.Prime ∧ 287500326945*x*y ∣ n ∧
      (n ≠ 287500326945*x*y → 43*(287500326945*x*y) ≤ n) := by
  obtain ⟨hx, hy, len⟩ := h
  obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp len
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨start, _, px, _, ex, xy, _, py, _, ey, _⟩ := hy
  have base : Scaled 287500326945 (xs.map fun (p,e) => p ^ e).prod :=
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

end W2531

namespace W2531

open ArithmeticFunction

private theorem sigmaPrime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_properDivisors_eq_one_iff_prime.mpr hp, Nat.add_comm]

private theorem sigmaBase : sigma 1 287500326945 = 574972231680 := by
  rw [show (287500326945 : ℕ) = 3*5*13*19*23*31*43*2531 by decide,
    isMultiplicative_sigma.map_mul_of_coprime
      (show Nat.Coprime (3*5*13*19*23*31*43) 2531 by decide),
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
    sigmaPrime (by norm_num : Nat.Prime 2531)]
  decide +kernel

private theorem coprimeBase {p : ℕ} (hp : 2533 ≤ p) (pp : p.Prime) :
    Nat.Coprime 287500326945 p := by
  have aux (d : ℕ) (hd : 0 < d) (hl : d ≤ 2531) : Nat.Coprime d p :=
    (Nat.coprime_of_lt_prime hd.ne' (by omega) pp).symm
  rw [show (287500326945 : ℕ) = 3*5*13*19*23*31*43*2531 by decide]
  repeat' first | apply Nat.Coprime.mul_left | exact aux _ (by decide) (by decide)

private theorem sigmaOne {x : ℕ} (hx : 2533 ≤ x) (px : x.Prime) :
    sigma 1 (287500326945*x) = 574972231680*(x+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (coprimeBase hx px),
    sigmaBase, sigmaPrime px]

theorem lower {x : ℕ} (hx : 2533 ≤ x) (px : x.Prime) (hd : (287500326945*x).Deficient) :
    20231 ≤ x := by
  have hs := sigmaOne hx px
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
  unfold Nat.Deficient at hd
  by_contra! small
  have eq : x = 20230 := by omega
  rw [eq] at px
  norm_num at px

theorem nextLower {x y : ℕ} (lo : 20231 ≤ x) (hxy : x < y) (py : y.Prime) :
    20233 ≤ y := by
  by_contra! small
  have eq : y = 20232 := by omega
  rw [eq] at py
  norm_num at py

theorem sigmaAll {x y : ℕ} (hx : 2533 ≤ x) (hxy : x < y) (px : x.Prime) (py : y.Prime) :
    sigma 1 (287500326945*x*y) = 574972231680*(x+1)*(y+1) := by
  have cy := (coprimeBase (by omega : 2533 ≤ y) py).mul_left
    (Nat.coprime_of_lt_prime px.ne_zero hxy py).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime cy, sigmaOne hx px, sigmaPrime py]

end W2531

namespace W2531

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

-- If the excess is 30 then (947407*x - 19165741056) divides the constant below.
private def admissible (x : ℕ) : Bool :=
  367343787982879689521 % (947407*x - 19165741056) != 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem checked :
    scan 143 (fun i => scan 143 (fun j => admissible (20231 + (143*i+j)))) = true := by
  decide +kernel

private theorem excludeThirty {x y : ℕ} (hx : 20231 ≤ x) (hy : x < y)
    (hu : x < 40460)
    (eq : 574972231680*(x+1)*(y+1) = 2*(287500326945*x*y)+30) : False := by
  let a := 947407*x - 19165741056
  let b := 947407*y - 19165741056
  have lo : 19165741056 ≤ 947407*x :=
    le_trans (by decide : 19165741056 ≤ 947407*20231) (Nat.mul_le_mul_left _ hx)
  have ha : a + 19165741056 = 947407*x := Nat.sub_add_cancel lo
  have hb : b + 19165741056 = 947407*y :=
    Nat.sub_add_cancel (lo.trans (Nat.mul_le_mul_left _ hy.le))
  have key : 367343787982879689521 = a*b := by
    have e := congrArg₂ (· * ·) ha hb
    nlinarith only [ha, hb, e, eq]
  have test := scan_ok (scan_ok checked (show (x-20231)/143 < 143 by omega))
    (show (x-20231)%143 < 143 by omega)
  rw [show 20231 + (143*((x-20231)/143)+(x-20231)%143) = x by omega] at test
  have bad : 367343787982879689521 % a = 0 := Nat.mod_eq_zero_of_dvd ⟨b,key⟩
  change (367343787982879689521 % a != 0) = true at test
  simp [bad] at test

theorem excess {x y E : ℕ} (hx : 20231 ≤ x) (hxy : x<y) (hy : 20233 ≤ y) (_h : 287500326945*x*y < 10^21)
    (ep : 0<E) (he : 574972231680*(x+1)*(y+1)=2*(287500326945*x*y)+E) :
    31 ≤ E ∧ E+31 ≤ (574972231680-287500326945)*(1+x+y) := by
  constructor
  · have hu : x < 40460 := by
      by_contra! high
      have low := Nat.mul_le_mul_right y high
      have succ : x+1 ≤ y := hxy
      nlinarith only [low, succ, he, ep]
    by_contra! small
    have thirty : E = 30 := by
      have left : 30 ∣ 574972231680*(x+1)*(y+1) :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 30 ∣ 574972231680) _) _
      rw [he] at left
      have right : 30 ∣ 2*(287500326945*x*y) := by
        rw [← mul_assoc, ← mul_assoc]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 30 ∣ 2*287500326945) _) _
      have dv := (Nat.dvd_add_right right).mp left
      clear he left right
      omega
    exact excludeThirty hx hxy hu (thirty ▸ he)
  · have large := Nat.mul_le_mul_right (y-20233) hx
    have bound : 20231*y + x*20233 ≤ x*y + 20231*20233 := by
      have expand := congrArg (x * ·) (Nat.sub_add_cancel hy)
      have expand' := congrArg (20231 * ·) (Nat.sub_add_cancel hy)
      nlinarith only [large, expand, expand']
    norm_num
    nlinarith only [bound, he, hx, hy]

end W2531
namespace W2531

private theorem digit {M x e : ℕ} (hx : 0<x) (hm : 32*x+62 ≤ M)
    (hl : 31≤e) (hh : e+31≤M+x*287471904735) :
    ∃ a b : ℕ, (31 ≤ a ∧ a+31 ≤ M) ∧
    (b=0 ∨ (31≤b ∧ b+31≤287471904735) ∨ b=287471904735) ∧ e=a+x*b := by
  by_cases h : e+31≤M
  · exact ⟨e,0,⟨hl,h⟩,Or.inl rfl,by simp⟩
  by_cases g : x*287471904735+31 ≤ e
  · exact ⟨e-x*287471904735,287471904735,by omega,by omega,by omega⟩
  let b := min ((e-31)/x) 287471904704
  have lo : 31 ≤ b := le_min ((Nat.le_div_iff_mul_le hx).mpr (by omega)) (by decide)
  have hi : b ≤ 287471904704 := min_le_right _ _
  have le : x*b ≤ e-31 := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hx).mp (min_le_left _ _)
  have lb : e ≤ x*b+31*x+31 := by
    rcases min_choice ((e-31)/x) 287471904704 with h1|h1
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
    (hl : 31≤e) (hh : e+31≤287471904735*(1+x+y)) :
    ∃ a b c : ℕ, (a=0 ∨ (31≤a ∧ a+31≤287471904735) ∨ a=287471904735) ∧
      (b=0 ∨ (31≤b ∧ b+31≤287471904735) ∨ b=287471904735) ∧
      (c=0 ∨ (31≤c ∧ c+31≤287471904735) ∨ c=287471904735) ∧ e=a+x*b+y*c := by
  obtain ⟨d,c,hd,hc,ec⟩ := digit (M:=287471904735+x*287471904735) (hx.trans hxy)
    (by omega) hl (by omega)
  obtain ⟨a,b,ha,hb,eb⟩ := digit (M:=287471904735) hx (by omega) hd.1 hd.2
  exact ⟨a,b,c,Or.inr (Or.inl ha),hb,hc,by rw [ec, eb]⟩
end W2531

namespace W2531

private theorem baseCoprimeTail {p : ℕ} (hp : 2533 ≤ p) (pp : p.Prime) :
    Nat.Coprime 287500326945 p := by
  have aux (d : ℕ) (hd : 0 < d) (hl : d ≤ 2531) : Nat.Coprime d p :=
    (Nat.coprime_of_lt_prime hd.ne' (by omega) pp).symm
  rw [show (287500326945 : ℕ) = 3*5*13*19*23*31*43*2531 by decide]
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

theorem combine {x y a b c : ℕ} (hx : 2533 ≤ x) (hxy : x < y) (px : x.Prime) (py : y.Prime)
    (ha : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 287500326945 ∧ ∑ i ∈ s, i = a)
    (hb : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 287500326945 ∧ ∑ i ∈ s, i = b)
    (hc : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 287500326945 ∧ ∑ i ∈ s, i = c) :
    ∃ s : Finset ℕ, s ⊆ Nat.properDivisors (287500326945*x*y) ∧
      ∑ i ∈ s, i = a + x*b + y*c := by
  have pos : 0 < (287500326945 : ℕ) := by decide
  have ab := appendScaled pos (dvd_refl _) px (baseCoprimeTail hx px) ha hb
  have cy := (baseCoprimeTail (by omega : 2533 ≤ y) py).mul_left
    (Nat.coprime_of_lt_prime px.ne_zero hxy py).symm
  exact appendScaled (Nat.mul_pos pos px.pos) (dvd_mul_right _ x) py cy ab hc

end W2531

namespace W2531

private def reachable (lim e : ℕ) : Prop :=
  ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 287500326945 ∧
    (∀ i ∈ s, i ≤ lim) ∧ ∑ i ∈ s, i = e

private theorem addDivisor {lim e d : ℕ} (h : reachable lim e) (lt : lim < d)
    (hd : 287500326945 % d = 0) (hs : d < 287500326945) : reachable d (d+e) := by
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
  | d :: ds => decide (0 < d ∧ d ≤ lim ∧ 287500326945 % d = 0) && validSeed (d-1) ds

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
  | [] => decide (t = 287471904735)
  | d :: ds => decide (lo < d ∧ d < 287500326945 ∧ 287500326945 % d = 0 ∧ d+61 ≤ t) &&
      grow d (d+t) ds

private theorem growSound {lo t : ℕ} {ds : List ℕ} (h : covered lo t)
    (hg : grow lo t ds = true) : ∃ lim, covered lim 287471904735 := by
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
  2185, 2451, 2531, 2795, 2945, 2967, 3565, 3705, 3999,
  4085, 4485, 4945, 5681, 6045, 6555, 6665, 7593, 7657,
  8385, 8835, 9269, 10621, 10695, 12255, 12655, 12857, 13547,
  14835, 17043, 17329, 18791, 19995, 22971, 25327, 27807, 28405,
  30659, 31863, 32903, 37965, 38285, 38571, 40641, 46345, 48089,
  51987, 53105, 56373, 58213, 64285, 67735, 75981, 78461, 85215,
  86645, 91977, 93955, 98709, 108833, 114855, 126635, 139035, 144267,
  153295, 159315, 164515, 174639, 176111, 192855, 203205, 235383, 240445,
  244283, 259935, 281865, 291065, 326499, 329251, 379905, 392305, 398567,
  459885, 493545, 528333, 544165, 582521, 625157, 721335, 732849, 756769,
  873195, 880555, 987753, 1019993, 1106047, 1176915, 1195701, 1221415, 1414829,
  1490759, 1632495, 1646255, 1747563, 1804603, 1875471, 1992835, 2067827, 2270307,
  2503159, 2641665, 2912605, 3059979, 3125785, 3318141, 3373823, 3664245, 3783845,
  4244487, 4472277, 4938765, 5099965, 5413809, 5530235, 5978505, 6203481, 7074145,
  7453795, 7509477, 7572773, 8737815, 9023015, 9377355, 10121469, 10339135, 11351535,
  12515795, 14378611, 15299895, 16590705, 16869115, 19379867, 21222435, 22361385, 22718319,
  23459839, 26881751, 27069045, 31017405, 32541067, 34287457, 37547385, 37863865, 43135833,
  43859699, 47560021, 50607345, 58139601, 64102637, 70379517, 71893055, 77597929, 80645253,
  96899335, 97623201, 102862371, 113591595, 117299195, 131579097, 134408755, 142680063, 162705335,
  171437285, 192307911, 215679165, 219298495, 232793787, 237800105, 290698005, 320513185, 351897585,
  387989645, 403226265, 445736941, 488116005, 514311855, 618280273, 657895485, 713400315, 833334281,
  961539555, 1008773077, 1163968935, 1337210823, 1474360651, 1854840819, 2228684705, 2500002843, 3026319231,
  3091401365, 4166671405, 4423081953, 5043865385, 6686054115, 7371803255, 9274204095, 12500014215, 15131596155,
  19166688463, 22115409765, 57500065389, 95833442315]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem baseCover (e : ℕ) (h : e=0 ∨ (31≤e ∧ e+31≤287471904735) ∨ e=287471904735) :
    ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 287500326945 ∧ ∑ i ∈ s, i = e := by
  obtain ⟨_, all⟩ := growSound initialCover
    (by decide +kernel : grow 31 110 tailDivisors = true)
  obtain ⟨s, sup, _, eq⟩ := all e h
  exact ⟨s, sup, eq⟩

end W2531

namespace W2687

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
          (43,1,true),(2687,1,false)] : List (ℕ × ℕ × Bool)) xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 2689) ∧ ys.length = 2) :
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    ∃ x y : ℕ, 2689 ≤ x ∧ x < y ∧ x.Prime ∧ y.Prime ∧ 305220615765*x*y ∣ n ∧
      (n ≠ 305220615765*x*y → 43*(305220615765*x*y) ≤ n) := by
  obtain ⟨hx, hy, len⟩ := h
  obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp len
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨start, _, px, _, ex, xy, _, py, _, ey, _⟩ := hy
  have base : Scaled 305220615765 (xs.map fun (p,e) => p ^ e).prod :=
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

end W2687

namespace W2687

open ArithmeticFunction

private theorem sigmaPrime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_properDivisors_eq_one_iff_prime.mpr hp, Nat.add_comm]

private theorem sigmaBase : sigma 1 305220615765 = 610397061120 := by
  rw [show (305220615765 : ℕ) = 3*5*13*19*23*31*43*2687 by decide,
    isMultiplicative_sigma.map_mul_of_coprime
      (show Nat.Coprime (3*5*13*19*23*31*43) 2687 by decide),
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
    sigmaPrime (by norm_num : Nat.Prime 2687)]
  decide +kernel

private theorem coprimeBase {p : ℕ} (hp : 2689 ≤ p) (pp : p.Prime) :
    Nat.Coprime 305220615765 p := by
  have aux (d : ℕ) (hd : 0 < d) (hl : d ≤ 2687) : Nat.Coprime d p :=
    (Nat.coprime_of_lt_prime hd.ne' (by omega) pp).symm
  rw [show (305220615765 : ℕ) = 3*5*13*19*23*31*43*2687 by decide]
  repeat' first | apply Nat.Coprime.mul_left | exact aux _ (by decide) (by decide)

private theorem sigmaOne {x : ℕ} (hx : 2689 ≤ x) (px : x.Prime) :
    sigma 1 (305220615765*x) = 610397061120*(x+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (coprimeBase hx px),
    sigmaBase, sigmaPrime px]

theorem lower {x : ℕ} (hx : 2689 ≤ x) (px : x.Prime) (hd : (305220615765*x).Deficient) :
    13829 ≤ x := by
  have hs := sigmaOne hx px
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
  unfold Nat.Deficient at hd
  have lowerBound : 13820 ≤ x := by omega
  by_contra! small
  rcases (show x = 13820 ∨ x = 13821 ∨ x = 13822 ∨ x = 13823 ∨ x = 13824 ∨ x = 13825 ∨ x = 13826 ∨ x = 13827 ∨ x = 13828 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at px

theorem nextLower {x y : ℕ} (lo : 13829 ≤ x) (hxy : x < y) (py : y.Prime) :
    13831 ≤ y := by
  by_contra! small
  have eq : y = 13830 := by omega
  rw [eq] at py
  norm_num at py

theorem sigmaAll {x y : ℕ} (hx : 2689 ≤ x) (hxy : x < y) (px : x.Prime) (py : y.Prime) :
    sigma 1 (305220615765*x*y) = 610397061120*(x+1)*(y+1) := by
  have cy := (coprimeBase (by omega : 2689 ≤ y) py).mul_left
    (Nat.coprime_of_lt_prime px.ne_zero hxy py).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime cy, sigmaOne hx px, sigmaPrime py]

end W2687

namespace W2687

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

-- If the excess is 30 then (1472347*x - 20346568704) divides the constant below.
private def admissible (x : ℕ) : Bool :=
  414012815235982395557 % (1472347*x - 20346568704) != 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem checked :
    scan 118 (fun i => scan 118 (fun j => admissible (13829 + (118*i+j)))) = true := by
  decide +kernel

private theorem excludeThirty {x y : ℕ} (hx : 13829 ≤ x) (hy : x < y)
    (hu : x < 27639)
    (eq : 610397061120*(x+1)*(y+1) = 2*(305220615765*x*y)+30) : False := by
  let a := 1472347*x - 20346568704
  let b := 1472347*y - 20346568704
  have lo : 20346568704 ≤ 1472347*x :=
    le_trans (by decide : 20346568704 ≤ 1472347*13829) (Nat.mul_le_mul_left _ hx)
  have ha : a + 20346568704 = 1472347*x := Nat.sub_add_cancel lo
  have hb : b + 20346568704 = 1472347*y :=
    Nat.sub_add_cancel (lo.trans (Nat.mul_le_mul_left _ hy.le))
  have key : 414012815235982395557 = a*b := by
    have e := congrArg₂ (· * ·) ha hb
    nlinarith only [ha, hb, e, eq]
  have test := scan_ok (scan_ok checked (show (x-13829)/118 < 118 by omega))
    (show (x-13829)%118 < 118 by omega)
  rw [show 13829 + (118*((x-13829)/118)+(x-13829)%118) = x by omega] at test
  have bad : 414012815235982395557 % a = 0 := Nat.mod_eq_zero_of_dvd ⟨b,key⟩
  change (414012815235982395557 % a != 0) = true at test
  simp [bad] at test

theorem excess {x y E : ℕ} (hx : 13829 ≤ x) (hxy : x<y) (hy : 13831 ≤ y) (_h : 305220615765*x*y < 10^21)
    (ep : 0<E) (he : 610397061120*(x+1)*(y+1)=2*(305220615765*x*y)+E) :
    31 ≤ E ∧ E+31 ≤ (610397061120-305220615765)*(1+x+y) := by
  constructor
  · have hu : x < 27639 := by
      by_contra! high
      have low := Nat.mul_le_mul_right y high
      have succ : x+1 ≤ y := hxy
      nlinarith only [low, succ, he, ep]
    by_contra! small
    have thirty : E = 30 := by
      have left : 30 ∣ 610397061120*(x+1)*(y+1) :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 30 ∣ 610397061120) _) _
      rw [he] at left
      have right : 30 ∣ 2*(305220615765*x*y) := by
        rw [← mul_assoc, ← mul_assoc]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 30 ∣ 2*305220615765) _) _
      have dv := (Nat.dvd_add_right right).mp left
      clear he left right
      omega
    exact excludeThirty hx hxy hu (thirty ▸ he)
  · have large := Nat.mul_le_mul_right (y-13831) hx
    have bound : 13829*y + x*13831 ≤ x*y + 13829*13831 := by
      have expand := congrArg (x * ·) (Nat.sub_add_cancel hy)
      have expand' := congrArg (13829 * ·) (Nat.sub_add_cancel hy)
      nlinarith only [large, expand, expand']
    norm_num
    nlinarith only [bound, he, hx, hy]

end W2687
namespace W2687

private theorem digit {M x e : ℕ} (hx : 0<x) (hm : 32*x+62 ≤ M)
    (hl : 31≤e) (hh : e+31≤M+x*305176445355) :
    ∃ a b : ℕ, (31 ≤ a ∧ a+31 ≤ M) ∧
    (b=0 ∨ (31≤b ∧ b+31≤305176445355) ∨ b=305176445355) ∧ e=a+x*b := by
  by_cases h : e+31≤M
  · exact ⟨e,0,⟨hl,h⟩,Or.inl rfl,by simp⟩
  by_cases g : x*305176445355+31 ≤ e
  · exact ⟨e-x*305176445355,305176445355,by omega,by omega,by omega⟩
  let b := min ((e-31)/x) 305176445324
  have lo : 31 ≤ b := le_min ((Nat.le_div_iff_mul_le hx).mpr (by omega)) (by decide)
  have hi : b ≤ 305176445324 := min_le_right _ _
  have le : x*b ≤ e-31 := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hx).mp (min_le_left _ _)
  have lb : e ≤ x*b+31*x+31 := by
    rcases min_choice ((e-31)/x) 305176445324 with h1|h1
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
    (hl : 31≤e) (hh : e+31≤305176445355*(1+x+y)) :
    ∃ a b c : ℕ, (a=0 ∨ (31≤a ∧ a+31≤305176445355) ∨ a=305176445355) ∧
      (b=0 ∨ (31≤b ∧ b+31≤305176445355) ∨ b=305176445355) ∧
      (c=0 ∨ (31≤c ∧ c+31≤305176445355) ∨ c=305176445355) ∧ e=a+x*b+y*c := by
  obtain ⟨d,c,hd,hc,ec⟩ := digit (M:=305176445355+x*305176445355) (hx.trans hxy)
    (by omega) hl (by omega)
  obtain ⟨a,b,ha,hb,eb⟩ := digit (M:=305176445355) hx (by omega) hd.1 hd.2
  exact ⟨a,b,c,Or.inr (Or.inl ha),hb,hc,by rw [ec, eb]⟩
end W2687

namespace W2687

private theorem baseCoprimeTail {p : ℕ} (hp : 2689 ≤ p) (pp : p.Prime) :
    Nat.Coprime 305220615765 p := by
  have aux (d : ℕ) (hd : 0 < d) (hl : d ≤ 2687) : Nat.Coprime d p :=
    (Nat.coprime_of_lt_prime hd.ne' (by omega) pp).symm
  rw [show (305220615765 : ℕ) = 3*5*13*19*23*31*43*2687 by decide]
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

theorem combine {x y a b c : ℕ} (hx : 2689 ≤ x) (hxy : x < y) (px : x.Prime) (py : y.Prime)
    (ha : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 305220615765 ∧ ∑ i ∈ s, i = a)
    (hb : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 305220615765 ∧ ∑ i ∈ s, i = b)
    (hc : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 305220615765 ∧ ∑ i ∈ s, i = c) :
    ∃ s : Finset ℕ, s ⊆ Nat.properDivisors (305220615765*x*y) ∧
      ∑ i ∈ s, i = a + x*b + y*c := by
  have pos : 0 < (305220615765 : ℕ) := by decide
  have ab := appendScaled pos (dvd_refl _) px (baseCoprimeTail hx px) ha hb
  have cy := (baseCoprimeTail (by omega : 2689 ≤ y) py).mul_left
    (Nat.coprime_of_lt_prime px.ne_zero hxy py).symm
  exact appendScaled (Nat.mul_pos pos px.pos) (dvd_mul_right _ x) py cy ab hc

end W2687

namespace W2687

private def reachable (lim e : ℕ) : Prop :=
  ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 305220615765 ∧
    (∀ i ∈ s, i ≤ lim) ∧ ∑ i ∈ s, i = e

private theorem addDivisor {lim e d : ℕ} (h : reachable lim e) (lt : lim < d)
    (hd : 305220615765 % d = 0) (hs : d < 305220615765) : reachable d (d+e) := by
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
  | d :: ds => decide (0 < d ∧ d ≤ lim ∧ 305220615765 % d = 0) && validSeed (d-1) ds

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
  | [] => decide (t = 305176445355)
  | d :: ds => decide (lo < d ∧ d < 305220615765 ∧ 305220615765 % d = 0 ∧ d+61 ≤ t) &&
      grow d (d+t) ds

private theorem growSound {lo t : ℕ} {ds : List ℕ} (h : covered lo t)
    (hg : grow lo t ds = true) : ∃ lim, covered lim 305176445355 := by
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
  2185, 2451, 2687, 2795, 2945, 2967, 3565, 3705, 3999,
  4085, 4485, 4945, 5681, 6045, 6555, 6665, 7657, 8061,
  8385, 8835, 9269, 10621, 10695, 12255, 12857, 13435, 13547,
  14835, 17043, 17329, 18791, 19995, 22971, 25327, 27807, 28405,
  30659, 31863, 34931, 38285, 38571, 40305, 40641, 46345, 51053,
  51987, 53105, 56373, 61801, 64285, 67735, 75981, 83297, 85215,
  86645, 91977, 93955, 104793, 114855, 115541, 126635, 139035, 153159,
  153295, 159315, 174655, 176111, 185403, 192855, 203205, 244283, 249891,
  255265, 259935, 281865, 309005, 329251, 346623, 379905, 398567, 416485,
  459885, 523965, 528333, 577705, 582521, 663689, 732849, 765795, 803413,
  880555, 927015, 987753, 1082861, 1174219, 1195701, 1221415, 1249455, 1502033,
  1582643, 1646255, 1733115, 1747563, 1915831, 1991067, 1992835, 2195279, 2410239,
  2641665, 2657443, 2912605, 3248583, 3318445, 3522657, 3581771, 3664245, 4017065,
  4506099, 4747929, 4938765, 5414305, 5747493, 5871095, 5978505, 6585837, 7510165,
  7572773, 7913215, 7972329, 8737815, 9579155, 9955335, 10745313, 10976395, 12051195,
  13287215, 15264847, 16242915, 17613285, 17908855, 20574359, 22530495, 22718319, 23739645,
  24905803, 28538627, 28737465, 32929185, 34546759, 36400789, 37863865, 39861645, 45794541,
  46563023, 50491417, 53726565, 61723077, 68053649, 74717409, 76324235, 82380733, 85615881,
  102871795, 103640277, 109202367, 113591595, 124529015, 139689069, 142693135, 151474251, 172733795,
  182003945, 204160947, 228972705, 232815115, 247142199, 252457085, 308615385, 340268245, 373587045,
  411903665, 428079405, 473210257, 518201385, 546011835, 656388421, 698445345, 757371255, 884697437,
  1020804735, 1070949529, 1235710995, 1419630771, 1565233927, 1969165263, 2366051285, 2654092311, 3212848587,
  3281942105, 4423487185, 4695701781, 5354747645, 7098153855, 7826169635, 9845826315, 13270461555, 16064242935,
  20348041051, 23478508905, 61044123153, 101740205255]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem baseCover (e : ℕ) (h : e=0 ∨ (31≤e ∧ e+31≤305176445355) ∨ e=305176445355) :
    ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 305220615765 ∧ ∑ i ∈ s, i = e := by
  obtain ⟨_, all⟩ := growSound initialCover
    (by decide +kernel : grow 31 110 tailDivisors = true)
  obtain ⟨s, sup, _, eq⟩ := all e h
  exact ⟨s, sup, eq⟩

end W2687

namespace W2693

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
          (43,1,true),(2693,1,false)] : List (ℕ × ℕ × Bool)) xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 2695) ∧ ys.length = 2) :
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    ∃ x y : ℕ, 2695 ≤ x ∧ x < y ∧ x.Prime ∧ y.Prime ∧ 305902165335*x*y ∣ n ∧
      (n ≠ 305902165335*x*y → 43*(305902165335*x*y) ≤ n) := by
  obtain ⟨hx, hy, len⟩ := h
  obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp len
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨start, _, px, _, ex, xy, _, py, _, ey, _⟩ := hy
  have base : Scaled 305902165335 (xs.map fun (p,e) => p ^ e).prod :=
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

end W2693

namespace W2693

open ArithmeticFunction

private theorem sigmaPrime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_properDivisors_eq_one_iff_prime.mpr hp, Nat.add_comm]

private theorem sigmaBase : sigma 1 305902165335 = 611759554560 := by
  rw [show (305902165335 : ℕ) = 3*5*13*19*23*31*43*2693 by decide,
    isMultiplicative_sigma.map_mul_of_coprime
      (show Nat.Coprime (3*5*13*19*23*31*43) 2693 by decide),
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
    sigmaPrime (by norm_num : Nat.Prime 2693)]
  decide +kernel

private theorem coprimeBase {p : ℕ} (hp : 2695 ≤ p) (pp : p.Prime) :
    Nat.Coprime 305902165335 p := by
  have aux (d : ℕ) (hd : 0 < d) (hl : d ≤ 2693) : Nat.Coprime d p :=
    (Nat.coprime_of_lt_prime hd.ne' (by omega) pp).symm
  rw [show (305902165335 : ℕ) = 3*5*13*19*23*31*43*2693 by decide]
  repeat' first | apply Nat.Coprime.mul_left | exact aux _ (by decide) (by decide)

private theorem sigmaOne {x : ℕ} (hx : 2695 ≤ x) (px : x.Prime) :
    sigma 1 (305902165335*x) = 611759554560*(x+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (coprimeBase hx px),
    sigmaBase, sigmaPrime px]

theorem lower {x : ℕ} (hx : 2695 ≤ x) (px : x.Prime) (hd : (305902165335*x).Deficient) :
    13669 ≤ x := by
  have hs := sigmaOne hx px
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
  unfold Nat.Deficient at hd
  have lowerBound : 13663 ≤ x := by omega
  by_contra! small
  rcases (show x = 13663 ∨ x = 13664 ∨ x = 13665 ∨ x = 13666 ∨ x = 13667 ∨ x = 13668 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at px

theorem nextLower {x y : ℕ} (lo : 13669 ≤ x) (hxy : x < y) (py : y.Prime) :
    13679 ≤ y := by
  have lowerBound : 13670 ≤ y := by omega
  by_contra! small
  rcases (show y = 13670 ∨ y = 13671 ∨ y = 13672 ∨ y = 13673 ∨ y = 13674 ∨ y = 13675 ∨ y = 13676 ∨ y = 13677 ∨ y = 13678 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at py

theorem sigmaAll {x y : ℕ} (hx : 2695 ≤ x) (hxy : x < y) (px : x.Prime) (py : y.Prime) :
    sigma 1 (305902165335*x*y) = 611759554560*(x+1)*(y+1) := by
  have cy := (coprimeBase (by omega : 2695 ≤ y) py).mul_left
    (Nat.coprime_of_lt_prime px.ne_zero hxy py).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime cy, sigmaOne hx px, sigmaPrime py]

end W2693

namespace W2693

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

-- If the excess is 30 then (1492537*x - 20391985152) divides the constant below.
private def admissible (x : ℕ) : Bool :=
  415863494231729781191 % (1492537*x - 20391985152) != 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem checked :
    scan 117 (fun i => scan 117 (fun j => admissible (13669 + (117*i+j)))) = true := by
  decide +kernel

private theorem excludeThirty {x y : ℕ} (hx : 13669 ≤ x) (hy : x < y)
    (hu : x < 27326)
    (eq : 611759554560*(x+1)*(y+1) = 2*(305902165335*x*y)+30) : False := by
  let a := 1492537*x - 20391985152
  let b := 1492537*y - 20391985152
  have lo : 20391985152 ≤ 1492537*x :=
    le_trans (by decide : 20391985152 ≤ 1492537*13669) (Nat.mul_le_mul_left _ hx)
  have ha : a + 20391985152 = 1492537*x := Nat.sub_add_cancel lo
  have hb : b + 20391985152 = 1492537*y :=
    Nat.sub_add_cancel (lo.trans (Nat.mul_le_mul_left _ hy.le))
  have key : 415863494231729781191 = a*b := by
    have e := congrArg₂ (· * ·) ha hb
    nlinarith only [ha, hb, e, eq]
  have test := scan_ok (scan_ok checked (show (x-13669)/117 < 117 by omega))
    (show (x-13669)%117 < 117 by omega)
  rw [show 13669 + (117*((x-13669)/117)+(x-13669)%117) = x by omega] at test
  have bad : 415863494231729781191 % a = 0 := Nat.mod_eq_zero_of_dvd ⟨b,key⟩
  change (415863494231729781191 % a != 0) = true at test
  simp [bad] at test

theorem excess {x y E : ℕ} (hx : 13669 ≤ x) (hxy : x<y) (hy : 13679 ≤ y) (_h : 305902165335*x*y < 10^21)
    (ep : 0<E) (he : 611759554560*(x+1)*(y+1)=2*(305902165335*x*y)+E) :
    31 ≤ E ∧ E+31 ≤ (611759554560-305902165335)*(1+x+y) := by
  constructor
  · have hu : x < 27326 := by
      by_contra! high
      have low := Nat.mul_le_mul_right y high
      have succ : x+1 ≤ y := hxy
      nlinarith only [low, succ, he, ep]
    by_contra! small
    have thirty : E = 30 := by
      have left : 30 ∣ 611759554560*(x+1)*(y+1) :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 30 ∣ 611759554560) _) _
      rw [he] at left
      have right : 30 ∣ 2*(305902165335*x*y) := by
        rw [← mul_assoc, ← mul_assoc]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 30 ∣ 2*305902165335) _) _
      have dv := (Nat.dvd_add_right right).mp left
      clear he left right
      omega
    exact excludeThirty hx hxy hu (thirty ▸ he)
  · have large := Nat.mul_le_mul_right (y-13679) hx
    have bound : 13669*y + x*13679 ≤ x*y + 13669*13679 := by
      have expand := congrArg (x * ·) (Nat.sub_add_cancel hy)
      have expand' := congrArg (13669 * ·) (Nat.sub_add_cancel hy)
      nlinarith only [large, expand, expand']
    norm_num
    nlinarith only [bound, he, hx, hy]

end W2693
namespace W2693

private theorem digit {M x e : ℕ} (hx : 0<x) (hm : 32*x+62 ≤ M)
    (hl : 31≤e) (hh : e+31≤M+x*305857389225) :
    ∃ a b : ℕ, (31 ≤ a ∧ a+31 ≤ M) ∧
    (b=0 ∨ (31≤b ∧ b+31≤305857389225) ∨ b=305857389225) ∧ e=a+x*b := by
  by_cases h : e+31≤M
  · exact ⟨e,0,⟨hl,h⟩,Or.inl rfl,by simp⟩
  by_cases g : x*305857389225+31 ≤ e
  · exact ⟨e-x*305857389225,305857389225,by omega,by omega,by omega⟩
  let b := min ((e-31)/x) 305857389194
  have lo : 31 ≤ b := le_min ((Nat.le_div_iff_mul_le hx).mpr (by omega)) (by decide)
  have hi : b ≤ 305857389194 := min_le_right _ _
  have le : x*b ≤ e-31 := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hx).mp (min_le_left _ _)
  have lb : e ≤ x*b+31*x+31 := by
    rcases min_choice ((e-31)/x) 305857389194 with h1|h1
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
    (hl : 31≤e) (hh : e+31≤305857389225*(1+x+y)) :
    ∃ a b c : ℕ, (a=0 ∨ (31≤a ∧ a+31≤305857389225) ∨ a=305857389225) ∧
      (b=0 ∨ (31≤b ∧ b+31≤305857389225) ∨ b=305857389225) ∧
      (c=0 ∨ (31≤c ∧ c+31≤305857389225) ∨ c=305857389225) ∧ e=a+x*b+y*c := by
  obtain ⟨d,c,hd,hc,ec⟩ := digit (M:=305857389225+x*305857389225) (hx.trans hxy)
    (by omega) hl (by omega)
  obtain ⟨a,b,ha,hb,eb⟩ := digit (M:=305857389225) hx (by omega) hd.1 hd.2
  exact ⟨a,b,c,Or.inr (Or.inl ha),hb,hc,by rw [ec, eb]⟩
end W2693

namespace W2693

private theorem baseCoprimeTail {p : ℕ} (hp : 2695 ≤ p) (pp : p.Prime) :
    Nat.Coprime 305902165335 p := by
  have aux (d : ℕ) (hd : 0 < d) (hl : d ≤ 2693) : Nat.Coprime d p :=
    (Nat.coprime_of_lt_prime hd.ne' (by omega) pp).symm
  rw [show (305902165335 : ℕ) = 3*5*13*19*23*31*43*2693 by decide]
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

theorem combine {x y a b c : ℕ} (hx : 2695 ≤ x) (hxy : x < y) (px : x.Prime) (py : y.Prime)
    (ha : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 305902165335 ∧ ∑ i ∈ s, i = a)
    (hb : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 305902165335 ∧ ∑ i ∈ s, i = b)
    (hc : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 305902165335 ∧ ∑ i ∈ s, i = c) :
    ∃ s : Finset ℕ, s ⊆ Nat.properDivisors (305902165335*x*y) ∧
      ∑ i ∈ s, i = a + x*b + y*c := by
  have pos : 0 < (305902165335 : ℕ) := by decide
  have ab := appendScaled pos (dvd_refl _) px (baseCoprimeTail hx px) ha hb
  have cy := (baseCoprimeTail (by omega : 2695 ≤ y) py).mul_left
    (Nat.coprime_of_lt_prime px.ne_zero hxy py).symm
  exact appendScaled (Nat.mul_pos pos px.pos) (dvd_mul_right _ x) py cy ab hc

end W2693

namespace W2693

private def reachable (lim e : ℕ) : Prop :=
  ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 305902165335 ∧
    (∀ i ∈ s, i ≤ lim) ∧ ∑ i ∈ s, i = e

private theorem addDivisor {lim e d : ℕ} (h : reachable lim e) (lt : lim < d)
    (hd : 305902165335 % d = 0) (hs : d < 305902165335) : reachable d (d+e) := by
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
  | d :: ds => decide (0 < d ∧ d ≤ lim ∧ 305902165335 % d = 0) && validSeed (d-1) ds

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
  | [] => decide (t = 305857389225)
  | d :: ds => decide (lo < d ∧ d < 305902165335 ∧ 305902165335 % d = 0 ∧ d+61 ≤ t) &&
      grow d (d+t) ds

private theorem growSound {lo t : ℕ} {ds : List ℕ} (h : covered lo t)
    (hg : grow lo t ds = true) : ∃ lim, covered lim 305857389225 := by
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
  2185, 2451, 2693, 2795, 2945, 2967, 3565, 3705, 3999,
  4085, 4485, 4945, 5681, 6045, 6555, 6665, 7657, 8079,
  8385, 8835, 9269, 10621, 10695, 12255, 12857, 13465, 13547,
  14835, 17043, 17329, 18791, 19995, 22971, 25327, 27807, 28405,
  30659, 31863, 35009, 38285, 38571, 40395, 40641, 46345, 51167,
  51987, 53105, 56373, 61939, 64285, 67735, 75981, 83483, 85215,
  86645, 91977, 93955, 105027, 114855, 115799, 126635, 139035, 153295,
  153501, 159315, 175045, 176111, 185817, 192855, 203205, 244283, 250449,
  255835, 259935, 281865, 309695, 329251, 347397, 379905, 398567, 417415,
  459885, 525135, 528333, 578995, 582521, 665171, 732849, 767505, 805207,
  880555, 929085, 987753, 1085279, 1176841, 1195701, 1221415, 1252245, 1505387,
  1586177, 1646255, 1736985, 1747563, 1920109, 1992835, 1995513, 2200181, 2415621,
  2641665, 2663377, 2912605, 3255837, 3325855, 3530523, 3589769, 3664245, 4026035,
  4516161, 4758531, 4938765, 5426395, 5760327, 5884205, 5978505, 6600543, 7526935,
  7572773, 7930885, 7990131, 8737815, 9600545, 9977565, 10769307, 11000905, 12078105,
  13316885, 15298933, 16279185, 17652615, 17948845, 20620301, 22580805, 22718319, 23792655,
  24961417, 28602353, 28801635, 33002715, 34623901, 36482071, 37863865, 39950655, 45896799,
  46666997, 50604163, 53846535, 61860903, 68205611, 74884251, 76494665, 82564687, 85807059,
  103101505, 103871703, 109446213, 113591595, 124807085, 140000991, 143011765, 151812489, 173119505,
  182410355, 204616833, 229483995, 233334985, 247694061, 253020815, 309304515, 341028055, 374421255,
  412823435, 429035295, 474266923, 519358515, 547231065, 657854119, 700004955, 759062445, 886672943,
  1023084165, 1073340931, 1238470305, 1422800769, 1568729053, 1973562357, 2371334615, 2660018829, 3220022793,
  3289270595, 4433364715, 4706187159, 5366704655, 7114003845, 7843645265, 9867811785, 13300094145, 16100113965,
  20393477689, 23530935795, 61180433067, 101967388445]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem baseCover (e : ℕ) (h : e=0 ∨ (31≤e ∧ e+31≤305857389225) ∨ e=305857389225) :
    ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 305902165335 ∧ ∑ i ∈ s, i = e := by
  obtain ⟨_, all⟩ := growSound initialCover
    (by decide +kernel : grow 31 110 tailDivisors = true)
  obtain ⟨s, sup, _, eq⟩ := all e h
  exact ⟨s, sup, eq⟩

end W2693

namespace W2699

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
          (43,1,true),(2699,1,false)] : List (ℕ × ℕ × Bool)) xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 2701) ∧ ys.length = 2) :
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    ∃ x y : ℕ, 2701 ≤ x ∧ x < y ∧ x.Prime ∧ y.Prime ∧ 306583714905*x*y ∣ n ∧
      (n ≠ 306583714905*x*y → 43*(306583714905*x*y) ≤ n) := by
  obtain ⟨hx, hy, len⟩ := h
  obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp len
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨start, _, px, _, ex, xy, _, py, _, ey, _⟩ := hy
  have base : Scaled 306583714905 (xs.map fun (p,e) => p ^ e).prod :=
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

end W2699

namespace W2699

open ArithmeticFunction

private theorem sigmaPrime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_properDivisors_eq_one_iff_prime.mpr hp, Nat.add_comm]

private theorem sigmaBase : sigma 1 306583714905 = 613122048000 := by
  rw [show (306583714905 : ℕ) = 3*5*13*19*23*31*43*2699 by decide,
    isMultiplicative_sigma.map_mul_of_coprime
      (show Nat.Coprime (3*5*13*19*23*31*43) 2699 by decide),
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
    sigmaPrime (by norm_num : Nat.Prime 2699)]
  decide +kernel

private theorem coprimeBase {p : ℕ} (hp : 2701 ≤ p) (pp : p.Prime) :
    Nat.Coprime 306583714905 p := by
  have aux (d : ℕ) (hd : 0 < d) (hl : d ≤ 2699) : Nat.Coprime d p :=
    (Nat.coprime_of_lt_prime hd.ne' (by omega) pp).symm
  rw [show (306583714905 : ℕ) = 3*5*13*19*23*31*43*2699 by decide]
  repeat' first | apply Nat.Coprime.mul_left | exact aux _ (by decide) (by decide)

private theorem sigmaOne {x : ℕ} (hx : 2701 ≤ x) (px : x.Prime) :
    sigma 1 (306583714905*x) = 613122048000*(x+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (coprimeBase hx px),
    sigmaBase, sigmaPrime px]

theorem lower {x : ℕ} (hx : 2701 ≤ x) (px : x.Prime) (hd : (306583714905*x).Deficient) :
    13513 ≤ x := by
  have hs := sigmaOne hx px
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
  unfold Nat.Deficient at hd
  have lowerBound : 13511 ≤ x := by omega
  by_contra! small
  rcases (show x = 13511 ∨ x = 13512 by omega) with
    rfl | rfl <;> norm_num at px

theorem nextLower {x y : ℕ} (lo : 13513 ≤ x) (hxy : x < y) (py : y.Prime) :
    13523 ≤ y := by
  have lowerBound : 13514 ≤ y := by omega
  by_contra! small
  rcases (show y = 13514 ∨ y = 13515 ∨ y = 13516 ∨ y = 13517 ∨ y = 13518 ∨ y = 13519 ∨ y = 13520 ∨ y = 13521 ∨ y = 13522 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at py

theorem sigmaAll {x y : ℕ} (hx : 2701 ≤ x) (hxy : x < y) (px : x.Prime) (py : y.Prime) :
    sigma 1 (306583714905*x*y) = 613122048000*(x+1)*(y+1) := by
  have cy := (coprimeBase (by omega : 2701 ≤ y) py).mul_left
    (Nat.coprime_of_lt_prime px.ne_zero hxy py).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime cy, sigmaOne hx px, sigmaPrime py]

end W2699

namespace W2699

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

-- If the excess is 30 then (1512727*x - 20437401600) divides the constant below.
private def admissible (x : ℕ) : Bool :=
  417718300368891210473 % (1512727*x - 20437401600) != 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem checked :
    scan 117 (fun i => scan 117 (fun j => admissible (13513 + (117*i+j)))) = true := by
  decide +kernel

private theorem excludeThirty {x y : ℕ} (hx : 13513 ≤ x) (hy : x < y)
    (hu : x < 27021)
    (eq : 613122048000*(x+1)*(y+1) = 2*(306583714905*x*y)+30) : False := by
  let a := 1512727*x - 20437401600
  let b := 1512727*y - 20437401600
  have lo : 20437401600 ≤ 1512727*x :=
    le_trans (by decide : 20437401600 ≤ 1512727*13513) (Nat.mul_le_mul_left _ hx)
  have ha : a + 20437401600 = 1512727*x := Nat.sub_add_cancel lo
  have hb : b + 20437401600 = 1512727*y :=
    Nat.sub_add_cancel (lo.trans (Nat.mul_le_mul_left _ hy.le))
  have key : 417718300368891210473 = a*b := by
    have e := congrArg₂ (· * ·) ha hb
    nlinarith only [ha, hb, e, eq]
  have test := scan_ok (scan_ok checked (show (x-13513)/117 < 117 by omega))
    (show (x-13513)%117 < 117 by omega)
  rw [show 13513 + (117*((x-13513)/117)+(x-13513)%117) = x by omega] at test
  have bad : 417718300368891210473 % a = 0 := Nat.mod_eq_zero_of_dvd ⟨b,key⟩
  change (417718300368891210473 % a != 0) = true at test
  simp [bad] at test

theorem excess {x y E : ℕ} (hx : 13513 ≤ x) (hxy : x<y) (hy : 13523 ≤ y) (_h : 306583714905*x*y < 10^21)
    (ep : 0<E) (he : 613122048000*(x+1)*(y+1)=2*(306583714905*x*y)+E) :
    31 ≤ E ∧ E+31 ≤ (613122048000-306583714905)*(1+x+y) := by
  constructor
  · have hu : x < 27021 := by
      by_contra! high
      have low := Nat.mul_le_mul_right y high
      have succ : x+1 ≤ y := hxy
      nlinarith only [low, succ, he, ep]
    by_contra! small
    have thirty : E = 30 := by
      have left : 30 ∣ 613122048000*(x+1)*(y+1) :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 30 ∣ 613122048000) _) _
      rw [he] at left
      have right : 30 ∣ 2*(306583714905*x*y) := by
        rw [← mul_assoc, ← mul_assoc]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 30 ∣ 2*306583714905) _) _
      have dv := (Nat.dvd_add_right right).mp left
      clear he left right
      omega
    exact excludeThirty hx hxy hu (thirty ▸ he)
  · have large := Nat.mul_le_mul_right (y-13523) hx
    have bound : 13513*y + x*13523 ≤ x*y + 13513*13523 := by
      have expand := congrArg (x * ·) (Nat.sub_add_cancel hy)
      have expand' := congrArg (13513 * ·) (Nat.sub_add_cancel hy)
      nlinarith only [large, expand, expand']
    norm_num
    nlinarith only [bound, he, hx, hy]

end W2699
namespace W2699

private theorem digit {M x e : ℕ} (hx : 0<x) (hm : 32*x+62 ≤ M)
    (hl : 31≤e) (hh : e+31≤M+x*306538333095) :
    ∃ a b : ℕ, (31 ≤ a ∧ a+31 ≤ M) ∧
    (b=0 ∨ (31≤b ∧ b+31≤306538333095) ∨ b=306538333095) ∧ e=a+x*b := by
  by_cases h : e+31≤M
  · exact ⟨e,0,⟨hl,h⟩,Or.inl rfl,by simp⟩
  by_cases g : x*306538333095+31 ≤ e
  · exact ⟨e-x*306538333095,306538333095,by omega,by omega,by omega⟩
  let b := min ((e-31)/x) 306538333064
  have lo : 31 ≤ b := le_min ((Nat.le_div_iff_mul_le hx).mpr (by omega)) (by decide)
  have hi : b ≤ 306538333064 := min_le_right _ _
  have le : x*b ≤ e-31 := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hx).mp (min_le_left _ _)
  have lb : e ≤ x*b+31*x+31 := by
    rcases min_choice ((e-31)/x) 306538333064 with h1|h1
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
    (hl : 31≤e) (hh : e+31≤306538333095*(1+x+y)) :
    ∃ a b c : ℕ, (a=0 ∨ (31≤a ∧ a+31≤306538333095) ∨ a=306538333095) ∧
      (b=0 ∨ (31≤b ∧ b+31≤306538333095) ∨ b=306538333095) ∧
      (c=0 ∨ (31≤c ∧ c+31≤306538333095) ∨ c=306538333095) ∧ e=a+x*b+y*c := by
  obtain ⟨d,c,hd,hc,ec⟩ := digit (M:=306538333095+x*306538333095) (hx.trans hxy)
    (by omega) hl (by omega)
  obtain ⟨a,b,ha,hb,eb⟩ := digit (M:=306538333095) hx (by omega) hd.1 hd.2
  exact ⟨a,b,c,Or.inr (Or.inl ha),hb,hc,by rw [ec, eb]⟩
end W2699

namespace W2699

private theorem baseCoprimeTail {p : ℕ} (hp : 2701 ≤ p) (pp : p.Prime) :
    Nat.Coprime 306583714905 p := by
  have aux (d : ℕ) (hd : 0 < d) (hl : d ≤ 2699) : Nat.Coprime d p :=
    (Nat.coprime_of_lt_prime hd.ne' (by omega) pp).symm
  rw [show (306583714905 : ℕ) = 3*5*13*19*23*31*43*2699 by decide]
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

theorem combine {x y a b c : ℕ} (hx : 2701 ≤ x) (hxy : x < y) (px : x.Prime) (py : y.Prime)
    (ha : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 306583714905 ∧ ∑ i ∈ s, i = a)
    (hb : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 306583714905 ∧ ∑ i ∈ s, i = b)
    (hc : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 306583714905 ∧ ∑ i ∈ s, i = c) :
    ∃ s : Finset ℕ, s ⊆ Nat.properDivisors (306583714905*x*y) ∧
      ∑ i ∈ s, i = a + x*b + y*c := by
  have pos : 0 < (306583714905 : ℕ) := by decide
  have ab := appendScaled pos (dvd_refl _) px (baseCoprimeTail hx px) ha hb
  have cy := (baseCoprimeTail (by omega : 2701 ≤ y) py).mul_left
    (Nat.coprime_of_lt_prime px.ne_zero hxy py).symm
  exact appendScaled (Nat.mul_pos pos px.pos) (dvd_mul_right _ x) py cy ab hc

end W2699

namespace W2699

private def reachable (lim e : ℕ) : Prop :=
  ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 306583714905 ∧
    (∀ i ∈ s, i ≤ lim) ∧ ∑ i ∈ s, i = e

private theorem addDivisor {lim e d : ℕ} (h : reachable lim e) (lt : lim < d)
    (hd : 306583714905 % d = 0) (hs : d < 306583714905) : reachable d (d+e) := by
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
  | d :: ds => decide (0 < d ∧ d ≤ lim ∧ 306583714905 % d = 0) && validSeed (d-1) ds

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
  | [] => decide (t = 306538333095)
  | d :: ds => decide (lo < d ∧ d < 306583714905 ∧ 306583714905 % d = 0 ∧ d+61 ≤ t) &&
      grow d (d+t) ds

private theorem growSound {lo t : ℕ} {ds : List ℕ} (h : covered lo t)
    (hg : grow lo t ds = true) : ∃ lim, covered lim 306538333095 := by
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
  2185, 2451, 2699, 2795, 2945, 2967, 3565, 3705, 3999,
  4085, 4485, 4945, 5681, 6045, 6555, 6665, 7657, 8097,
  8385, 8835, 9269, 10621, 10695, 12255, 12857, 13495, 13547,
  14835, 17043, 17329, 18791, 19995, 22971, 25327, 27807, 28405,
  30659, 31863, 35087, 38285, 38571, 40485, 40641, 46345, 51281,
  51987, 53105, 56373, 62077, 64285, 67735, 75981, 83669, 85215,
  86645, 91977, 93955, 105261, 114855, 116057, 126635, 139035, 153295,
  153843, 159315, 175435, 176111, 186231, 192855, 203205, 244283, 251007,
  256405, 259935, 281865, 310385, 329251, 348171, 379905, 398567, 418345,
  459885, 526305, 528333, 580285, 582521, 666653, 732849, 769215, 807001,
  880555, 931155, 987753, 1087697, 1179463, 1195701, 1221415, 1255035, 1508741,
  1589711, 1646255, 1740855, 1747563, 1924387, 1992835, 1999959, 2205083, 2421003,
  2641665, 2669311, 2912605, 3263091, 3333265, 3538389, 3597767, 3664245, 4035005,
  4526223, 4769133, 4938765, 5438485, 5773161, 5897315, 5978505, 6615249, 7543705,
  7572773, 7948555, 8007933, 8737815, 9621935, 9999795, 10793301, 11025415, 12105015,
  13346555, 15333019, 16315455, 17691945, 17988835, 20666243, 22631115, 22718319, 23845665,
  25017031, 28666079, 28865805, 33076245, 34701043, 36563353, 37863865, 40039665, 45999057,
  46770971, 50716909, 53966505, 61998729, 68357573, 75051093, 76665095, 82748641, 85998237,
  103331215, 104103129, 109690059, 113591595, 125085155, 140312913, 143330395, 152150727, 173505215,
  182816765, 205072719, 229995285, 233854855, 248245923, 253584545, 309993645, 341787865, 375255465,
  413743205, 429991185, 475323589, 520515645, 548450295, 659319817, 701564565, 760753635, 888648449,
  1025363595, 1075732333, 1241229615, 1425970767, 1572224179, 1977959451, 2376617945, 2665945347, 3227196999,
  3296599085, 4443242245, 4716672537, 5378661665, 7129853835, 7861120895, 9889797255, 13329726735, 16135984995,
  20438914327, 23583362685, 61316742981, 102194571635]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem baseCover (e : ℕ) (h : e=0 ∨ (31≤e ∧ e+31≤306538333095) ∨ e=306538333095) :
    ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 306583714905 ∧ ∑ i ∈ s, i = e := by
  obtain ⟨_, all⟩ := growSound initialCover
    (by decide +kernel : grow 31 110 tailDivisors = true)
  obtain ⟨s, sup, _, eq⟩ := all e h
  exact ⟨s, sup, eq⟩

end W2699

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro xs ys h _ n hn hw hdef
    obtain ⟨x,y,hx,hxy,px,py,dvd,big⟩ := W2531.extract xs ys h
    have le : 287500326945*x*y ≤ n := Nat.le_of_dvd hw.1.pos dvd
    have lt : 287500326945*x < n := by
      have hp : 0 < 287500326945*x := Nat.mul_pos (by decide) px.pos
      apply lt_of_lt_of_le _ le
      simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (show 1 < y by omega) hp
    have lo := W2531.lower hx px (hdef _ (Nat.mem_properDivisors.mpr ⟨(dvd_mul_right _ y).trans dvd,lt⟩))
    have low := Nat.mul_le_mul_right y (Nat.mul_le_mul_left 287500326945 lo)
    have top := le.trans_lt hn
    have hy : y ≤ 400000 := by omega
    have eq : n=287500326945*x*y := by
      by_contra ne
      have limit : 43*(287500326945*x*y) ≤ n := big ne
      omega
    rw [eq] at hw
    let N := 287500326945*x*y
    let E := (∑ d ∈ N.properDivisors, d) - N
    have ab : N < ∑ d ∈ N.properDivisors, d := hw.1
    have ep : 0 < E := Nat.sub_pos_of_lt ab
    have ss := W2531.sigmaAll hx hxy px py
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at ss
    have he : 574972231680*(x+1)*(y+1) = 2*N+E := by
      rw [← ss]
      change (∑ d ∈ N.properDivisors, d)+N = _
      unfold E
      omega
    obtain ⟨l,u⟩ := W2531.excess lo hxy (W2531.nextLower lo hxy py) top ep he
    obtain ⟨a,b,c,ha,hb,hc,e⟩ := W2531.digits px.pos hxy hy l u
    obtain ⟨s,sub,sum⟩ := W2531.combine hx hxy px py (W2531.baseCover a ha)
      (W2531.baseCover b hb) (W2531.baseCover c hc)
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
    obtain ⟨x,y,hx,hxy,px,py,dvd,big⟩ := W2687.extract xs ys h
    have le : 305220615765*x*y ≤ n := Nat.le_of_dvd hw.1.pos dvd
    have lt : 305220615765*x < n := by
      have hp : 0 < 305220615765*x := Nat.mul_pos (by decide) px.pos
      apply lt_of_lt_of_le _ le
      simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (show 1 < y by omega) hp
    have lo := W2687.lower hx px (hdef _ (Nat.mem_properDivisors.mpr ⟨(dvd_mul_right _ y).trans dvd,lt⟩))
    have low := Nat.mul_le_mul_right y (Nat.mul_le_mul_left 305220615765 lo)
    have top := le.trans_lt hn
    have hy : y ≤ 400000 := by omega
    have eq : n=305220615765*x*y := by
      by_contra ne
      have limit : 43*(305220615765*x*y) ≤ n := big ne
      omega
    rw [eq] at hw
    let N := 305220615765*x*y
    let E := (∑ d ∈ N.properDivisors, d) - N
    have ab : N < ∑ d ∈ N.properDivisors, d := hw.1
    have ep : 0 < E := Nat.sub_pos_of_lt ab
    have ss := W2687.sigmaAll hx hxy px py
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at ss
    have he : 610397061120*(x+1)*(y+1) = 2*N+E := by
      rw [← ss]
      change (∑ d ∈ N.properDivisors, d)+N = _
      unfold E
      omega
    obtain ⟨l,u⟩ := W2687.excess lo hxy (W2687.nextLower lo hxy py) top ep he
    obtain ⟨a,b,c,ha,hb,hc,e⟩ := W2687.digits px.pos hxy hy l u
    obtain ⟨s,sub,sum⟩ := W2687.combine hx hxy px py (W2687.baseCover a ha)
      (W2687.baseCover b hb) (W2687.baseCover c hc)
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
    obtain ⟨x,y,hx,hxy,px,py,dvd,big⟩ := W2693.extract xs ys h
    have le : 305902165335*x*y ≤ n := Nat.le_of_dvd hw.1.pos dvd
    have lt : 305902165335*x < n := by
      have hp : 0 < 305902165335*x := Nat.mul_pos (by decide) px.pos
      apply lt_of_lt_of_le _ le
      simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (show 1 < y by omega) hp
    have lo := W2693.lower hx px (hdef _ (Nat.mem_properDivisors.mpr ⟨(dvd_mul_right _ y).trans dvd,lt⟩))
    have low := Nat.mul_le_mul_right y (Nat.mul_le_mul_left 305902165335 lo)
    have top := le.trans_lt hn
    have hy : y ≤ 400000 := by omega
    have eq : n=305902165335*x*y := by
      by_contra ne
      have limit : 43*(305902165335*x*y) ≤ n := big ne
      omega
    rw [eq] at hw
    let N := 305902165335*x*y
    let E := (∑ d ∈ N.properDivisors, d) - N
    have ab : N < ∑ d ∈ N.properDivisors, d := hw.1
    have ep : 0 < E := Nat.sub_pos_of_lt ab
    have ss := W2693.sigmaAll hx hxy px py
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at ss
    have he : 611759554560*(x+1)*(y+1) = 2*N+E := by
      rw [← ss]
      change (∑ d ∈ N.properDivisors, d)+N = _
      unfold E
      omega
    obtain ⟨l,u⟩ := W2693.excess lo hxy (W2693.nextLower lo hxy py) top ep he
    obtain ⟨a,b,c,ha,hb,hc,e⟩ := W2693.digits px.pos hxy hy l u
    obtain ⟨s,sub,sum⟩ := W2693.combine hx hxy px py (W2693.baseCover a ha)
      (W2693.baseCover b hb) (W2693.baseCover c hc)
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
    obtain ⟨x,y,hx,hxy,px,py,dvd,big⟩ := W2699.extract xs ys h
    have le : 306583714905*x*y ≤ n := Nat.le_of_dvd hw.1.pos dvd
    have lt : 306583714905*x < n := by
      have hp : 0 < 306583714905*x := Nat.mul_pos (by decide) px.pos
      apply lt_of_lt_of_le _ le
      simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (show 1 < y by omega) hp
    have lo := W2699.lower hx px (hdef _ (Nat.mem_properDivisors.mpr ⟨(dvd_mul_right _ y).trans dvd,lt⟩))
    have low := Nat.mul_le_mul_right y (Nat.mul_le_mul_left 306583714905 lo)
    have top := le.trans_lt hn
    have hy : y ≤ 400000 := by omega
    have eq : n=306583714905*x*y := by
      by_contra ne
      have limit : 43*(306583714905*x*y) ≤ n := big ne
      omega
    rw [eq] at hw
    let N := 306583714905*x*y
    let E := (∑ d ∈ N.properDivisors, d) - N
    have ab : N < ∑ d ∈ N.properDivisors, d := hw.1
    have ep : 0 < E := Nat.sub_pos_of_lt ab
    have ss := W2699.sigmaAll hx hxy px py
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at ss
    have he : 613122048000*(x+1)*(y+1) = 2*N+E := by
      rw [← ss]
      change (∑ d ∈ N.properDivisors, d)+N = _
      unfold E
      omega
    obtain ⟨l,u⟩ := W2699.excess lo hxy (W2699.nextLower lo hxy py) top ep he
    obtain ⟨a,b,c,ha,hb,hc,e⟩ := W2699.digits px.pos hxy hy l u
    obtain ⟨s,sub,sum⟩ := W2699.combine hx hxy px py (W2699.baseCover a ha)
      (W2699.baseCover b hb) (W2699.baseCover c hc)
    rw [← e] at sum
    apply hw.2
    refine ⟨hw.1.pos, N.properDivisors \ s, Finset.sdiff_subset, ?_⟩
    have tot := Finset.sum_sdiff (f := fun d : ℕ => d) sub
    rw [sum] at tot
    change (∑ d ∈ N.properDivisors \ s, d) = N
    change (∑ d ∈ N.properDivisors \ s, d) + E = ∑ d ∈ N.properDivisors, d at tot
    unfold E at tot
    omega
