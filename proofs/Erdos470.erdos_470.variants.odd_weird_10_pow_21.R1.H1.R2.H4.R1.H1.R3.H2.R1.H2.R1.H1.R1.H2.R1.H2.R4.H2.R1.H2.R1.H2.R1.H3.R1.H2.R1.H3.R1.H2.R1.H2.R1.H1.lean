import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1
-- Credit: @Smart-turtle
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, false), (31, 1, false), (47, 1, false), (421, 1, false)] 423 2 (10 ^ 21)


namespace W421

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
        ([(3,1,true),(5,1,true),(13,1,true),(19,1,true),(23,1,false),(31,1,false),
          (47,1,false),(421,1,false)] : List (ℕ × ℕ × Bool)) xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 423) ∧ ys.length = 2) :
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    ∃ x y : ℕ, 423 ≤ x ∧ x < y ∧ x.Prime ∧ y.Prime ∧ 52270625355*x*y ∣ n ∧
      (n ≠ 52270625355*x*y → 23*(52270625355*x*y) ≤ n) := by
  obtain ⟨hx, hy, len⟩ := h
  obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp len
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨start, _, px, _, ex, xy, _, py, _, ey, _⟩ := hy
  have base : Scaled 52270625355 (xs.map fun (p,e) => p ^ e).prod :=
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

end W421

namespace W421

open ArithmeticFunction

private theorem sigmaPrime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_properDivisors_eq_one_iff_prime.mpr hp, Nat.add_comm]

private theorem sigmaBase : sigma 1 52270625355 = 104540405760 := by
  rw [show (52270625355 : ℕ) = 3*5*13*19*23*31*47*421 by decide,
    isMultiplicative_sigma.map_mul_of_coprime
      (show Nat.Coprime (3*5*13*19*23*31*47) 421 by decide),
    isMultiplicative_sigma.map_mul_of_coprime
      (show Nat.Coprime (3*5*13*19*23*31) 47 by decide),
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
    sigmaPrime (by norm_num : Nat.Prime 47),
    sigmaPrime (by norm_num : Nat.Prime 421)]
  decide +kernel

private theorem coprimeBase {p : ℕ} (hp : 423 ≤ p) (pp : p.Prime) :
    Nat.Coprime 52270625355 p := by
  have aux (d : ℕ) (hd : 0 < d) (hl : d ≤ 421) : Nat.Coprime d p :=
    (Nat.coprime_of_lt_prime hd.ne' (by omega) pp).symm
  rw [show (52270625355 : ℕ) = 3*5*13*19*23*31*47*421 by decide]
  repeat' first | apply Nat.Coprime.mul_left | exact aux _ (by decide) (by decide)

private theorem sigmaOne {x : ℕ} (hx : 423 ≤ x) (px : x.Prime) :
    sigma 1 (52270625355*x) = 104540405760*(x+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (coprimeBase hx px),
    sigmaBase, sigmaPrime px]

theorem lower {x : ℕ} (hx : 423 ≤ x) (px : x.Prime) (hd : (52270625355*x).Deficient) :
    123726 ≤ x := by
  have hs := sigmaOne hx px
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
  unfold Nat.Deficient at hd
  have h : 123724 ≤ x := by omega
  by_contra! small
  rcases (show x = 123724 ∨ x = 123725 by omega) with rfl | rfl <;> norm_num at px

theorem sigmaAll {x y : ℕ} (hx : 423 ≤ x) (hxy : x < y) (px : x.Prime) (py : y.Prime) :
    sigma 1 (52270625355*x*y) = 104540405760*(x+1)*(y+1) := by
  have cy := (coprimeBase (by omega : 423 ≤ y) py).mul_left
    (Nat.coprime_of_lt_prime px.ne_zero hxy py).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime cy, sigmaOne hx px, sigmaPrime py]

end W421

namespace W421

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

-- If the excess is 30 then (28165*x - 3484680192) divides the constant below.
private def admissible (x : ℕ) : Bool :=
  12143094186534736379 % (28165*x - 3484680192) != 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem checked :
    scan 121 (fun i => scan 121 (fun j => admissible (123726 + (121*i+j)))) = true := by
  decide +kernel

private theorem excludeThirty {x y : ℕ} (hx : 123726 ≤ x) (hy : x < y)
    (hu : x < 138316)
    (eq : 104540405760*(x+1)*(y+1) = 2*(52270625355*x*y)+30) : False := by
  let a := 28165*x - 3484680192
  let b := 28165*y - 3484680192
  have lo : 3484680192 ≤ 28165*x :=
    le_trans (by decide : 3484680192 ≤ 28165*123726) (Nat.mul_le_mul_left _ hx)
  have ha : a + 3484680192 = 28165*x := Nat.sub_add_cancel lo
  have hb : b + 3484680192 = 28165*y :=
    Nat.sub_add_cancel (lo.trans (Nat.mul_le_mul_left _ hy.le))
  have key : 12143094186534736379 = a*b := by
    have e := congrArg₂ (· * ·) ha hb
    nlinarith only [ha, hb, e, eq]
  have test := scan_ok (scan_ok checked (show (x-123726)/121 < 121 by omega))
    (show (x-123726)%121 < 121 by omega)
  rw [show 123726 + (121*((x-123726)/121)+(x-123726)%121) = x by omega] at test
  have bad : 12143094186534736379 % a = 0 := Nat.mod_eq_zero_of_dvd ⟨b,key⟩
  change (12143094186534736379 % a != 0) = true at test
  simp [bad] at test

theorem excess {x y E : ℕ} (hx : 123726 ≤ x) (hxy : x<y) (h : 52270625355*x*y < 10^21)
    (ep : 0<E) (he : 104540405760*(x+1)*(y+1)=2*(52270625355*x*y)+E) :
    31 ≤ E ∧ E+31 ≤ (104540405760-52270625355)*(1+x+y) := by
  constructor
  · have hu : x < 138316 := by
      by_contra! high
      have lo := Nat.mul_le_mul_left 52270625355 (Nat.mul_le_mul high (high.trans hxy.le))
      rw [← mul_assoc 52270625355 x y] at lo
      omega
    by_contra! small
    have thirty : E = 30 := by
      have left : 30 ∣ 104540405760*(x+1)*(y+1) :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 30 ∣ 104540405760) _) _
      rw [he] at left
      have right : 30 ∣ 2*(52270625355*x*y) := by
        rw [← mul_assoc, ← mul_assoc]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 30 ∣ 2*52270625355) _) _
      have dv := (Nat.dvd_add_right right).mp left
      clear he h left right
      omega
    exact excludeThirty hx hxy hu (thirty ▸ he)
  · have large := Nat.mul_le_mul_right y hx
    norm_num
    nlinarith only [large, he, hxy, hx]

end W421
namespace W421

private theorem digit {M x e : ℕ} (hx : 0<x) (hm : 32*x+62 ≤ M)
    (hl : 31≤e) (hh : e+31≤M+x*52269780405) :
    ∃ a b : ℕ, (31 ≤ a ∧ a+31 ≤ M) ∧
    (b=0 ∨ (31≤b ∧ b+31≤52269780405) ∨ b=52269780405) ∧ e=a+x*b := by
  by_cases h : e+31≤M
  · exact ⟨e,0,⟨hl,h⟩,Or.inl rfl,by simp⟩
  by_cases g : x*52269780405+31 ≤ e
  · exact ⟨e-x*52269780405,52269780405,by omega,by omega,by omega⟩
  let b := min ((e-31)/x) 52269780374
  have lo : 31 ≤ b := le_min ((Nat.le_div_iff_mul_le hx).mpr (by omega)) (by decide)
  have hi : b ≤ 52269780374 := min_le_right _ _
  have le : x*b ≤ e-31 := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hx).mp (min_le_left _ _)
  have lb : e ≤ x*b+31*x+31 := by
    rcases min_choice ((e-31)/x) 52269780374 with h1|h1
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
    (hl : 31≤e) (hh : e+31≤52269780405*(1+x+y)) :
    ∃ a b c : ℕ, (a=0 ∨ (31≤a ∧ a+31≤52269780405) ∨ a=52269780405) ∧
      (b=0 ∨ (31≤b ∧ b+31≤52269780405) ∨ b=52269780405) ∧
      (c=0 ∨ (31≤c ∧ c+31≤52269780405) ∨ c=52269780405) ∧ e=a+x*b+y*c := by
  obtain ⟨d,c,hd,hc,ec⟩ := digit (M:=52269780405+x*52269780405) (hx.trans hxy)
    (by omega) hl (by omega)
  obtain ⟨a,b,ha,hb,eb⟩ := digit (M:=52269780405) hx (by omega) hd.1 hd.2
  exact ⟨a,b,c,Or.inr (Or.inl ha),hb,hc,by rw [ec, eb]⟩
end W421

namespace W421

private theorem baseCoprimeTail {p : ℕ} (hp : 423 ≤ p) (pp : p.Prime) :
    Nat.Coprime 52270625355 p := by
  have aux (d : ℕ) (hd : 0 < d) (hl : d ≤ 421) : Nat.Coprime d p :=
    (Nat.coprime_of_lt_prime hd.ne' (by omega) pp).symm
  rw [show (52270625355 : ℕ) = 3*5*13*19*23*31*47*421 by decide]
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

theorem combine {x y a b c : ℕ} (hx : 423 ≤ x) (hxy : x < y) (px : x.Prime) (py : y.Prime)
    (ha : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 52270625355 ∧ ∑ i ∈ s, i = a)
    (hb : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 52270625355 ∧ ∑ i ∈ s, i = b)
    (hc : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 52270625355 ∧ ∑ i ∈ s, i = c) :
    ∃ s : Finset ℕ, s ⊆ Nat.properDivisors (52270625355*x*y) ∧
      ∑ i ∈ s, i = a + x*b + y*c := by
  have pos : 0 < (52270625355 : ℕ) := by decide
  have ab := appendScaled pos (dvd_refl _) px (baseCoprimeTail hx px) ha hb
  have cy := (baseCoprimeTail (by omega : 423 ≤ y) py).mul_left
    (Nat.coprime_of_lt_prime px.ne_zero hxy py).symm
  exact appendScaled (Nat.mul_pos pos px.pos) (dvd_mul_right _ x) py cy ab hc

end W421

namespace W421

private def reachable (lim e : ℕ) : Prop :=
  ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 52270625355 ∧
    (∀ i ∈ s, i ≤ lim) ∧ ∑ i ∈ s, i = e

private theorem addDivisor {lim e d : ℕ} (h : reachable lim e) (lt : lim < d)
    (hd : 52270625355 % d = 0) (hs : d < 52270625355) : reachable d (d+e) := by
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
  | d :: ds => decide (0 < d ∧ d ≤ lim ∧ 52270625355 % d = 0) && validSeed (d-1) ds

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
  | [] => decide (t = 52269780405)
  | d :: ds => decide (lo < d ∧ d < 52270625355 ∧ 52270625355 % d = 0 ∧ d+61 ≤ t) &&
      grow d (d+t) ds

private theorem growSound {lo t : ℕ} {ds : List ℕ} (h : covered lo t)
    (hg : grow lo t ds = true) : ∃ lim, covered lim 52269780405 := by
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
  39, 47, 57, 65, 69, 93, 95, 115, 141,
  155, 195, 235, 247, 285, 299, 345, 403, 421,
  437, 465, 589, 611, 705, 713, 741, 893, 897,
  1081, 1209, 1235, 1263, 1311, 1457, 1495, 1767, 1833,
  2015, 2105, 2139, 2185, 2679, 2945, 3055, 3243, 3565,
  3705, 4371, 4465, 4485, 5405, 5473, 5681, 6045, 6315,
  6555, 7285, 7657, 7999, 8835, 9165, 9269, 9683, 10695,
  11609, 13051, 13395, 13547, 14053, 16215, 16419, 17043, 18941,
  19787, 20539, 21855, 22971, 23997, 27365, 27683, 27807, 28405,
  29049, 33511, 34827, 38285, 39153, 39995, 40641, 42159, 46345,
  48415, 56823, 58045, 59361, 61617, 65255, 67735, 70265, 82095,
  83049, 85215, 94705, 98935, 100533, 102695, 103987, 114855, 119985,
  125879, 138415, 139035, 145245, 167555, 169663, 174135, 176111, 183977,
  195765, 203205, 210795, 247969, 257231, 267007, 284115, 296805, 300173,
  308085, 311961, 359879, 375953, 377637, 415245, 435643, 455101, 502665,
  508989, 519935, 528333, 551931, 613397, 629395, 636709, 743907, 771693,
  801021, 848315, 880555, 900519, 919885, 1079637, 1127859, 1239845, 1286155,
  1306929, 1335035, 1365303, 1500865, 1559805, 1799395, 1840191, 1879765, 1888185,
  1910127, 2178215, 2275505, 2391701, 2544945, 2641665, 2759655, 3066985, 3183545,
  3223597, 3719535, 3858465, 3902249, 4005105, 4502595, 4887389, 5398185, 5639295,
  5703287, 5916313, 6534645, 6826515, 7175103, 7974161, 8277217, 8646919, 9200955,
  9550635, 9670791, 11654543, 11706747, 11958505, 14108131, 14662167, 16117985, 17109861,
  17748939, 19511245, 23922483, 24436945, 24831651, 25940757, 28516435, 29581565, 34963629,
  35875515, 39870805, 41386085, 42324393, 43234595, 48353955, 58272715, 58533735, 70540655,
  73310835, 74142731, 85549305, 88744695, 112409947, 119612415, 124158255, 129703785, 151509059,
  174818145, 183405703, 211621965, 222428193, 268054489, 337229841, 370713655, 454527177, 550217109,
  562049735, 757545295, 804163467, 917028515, 1112140965, 1340272445, 1686149205, 2272635885, 2751085545,
  3484708357, 4020817335, 10454125071, 17423541785]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem baseCover (e : ℕ) (h : e=0 ∨ (31≤e ∧ e+31≤52269780405) ∨ e=52269780405) :
    ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 52270625355 ∧ ∑ i ∈ s, i = e := by
  obtain ⟨_, all⟩ := growSound initialCover
    (by decide +kernel : grow 31 110 tailDivisors = true)
  obtain ⟨s, sup, _, eq⟩ := all e h
  exact ⟨s, sup, eq⟩

end W421

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro xs ys h _ n hn hw hdef
  obtain ⟨x,y,hx,hxy,px,py,dvd,big⟩ := W421.extract xs ys h
  have le : 52270625355*x*y ≤ n := Nat.le_of_dvd hw.1.pos dvd
  have lt : 52270625355*x < n := by
    have hp : 0 < 52270625355*x := Nat.mul_pos (by decide) px.pos
    apply lt_of_lt_of_le _ le
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (show 1 < y by omega) hp
  have lo := W421.lower hx px (hdef _ (Nat.mem_properDivisors.mpr ⟨(dvd_mul_right _ y).trans dvd,lt⟩))
  have low := Nat.mul_le_mul_right y (Nat.mul_le_mul_left 52270625355 lo)
  have top := le.trans_lt hn
  have hy : y ≤ 200000 := by omega
  have eq : n=52270625355*x*y := by
    by_contra ne
    have limit : 23*(52270625355*x*y) ≤ n := big ne
    omega
  rw [eq] at hw
  let N := 52270625355*x*y
  let E := (∑ d ∈ N.properDivisors, d) - N
  have ab : N < ∑ d ∈ N.properDivisors, d := hw.1
  have ep : 0 < E := Nat.sub_pos_of_lt ab
  have ss := W421.sigmaAll hx hxy px py
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at ss
  have he : 104540405760*(x+1)*(y+1) = 2*N+E := by
    rw [← ss]
    change (∑ d ∈ N.properDivisors, d)+N = _
    unfold E
    omega
  obtain ⟨l,u⟩ := W421.excess lo hxy top ep he
  obtain ⟨a,b,c,ha,hb,hc,e⟩ := W421.digits px.pos hxy hy l u
  obtain ⟨s,sub,sum⟩ := W421.combine hx hxy px py (W421.baseCover a ha)
    (W421.baseCover b hb) (W421.baseCover c hc)
  rw [← e] at sum
  apply hw.2
  refine ⟨hw.1.pos, N.properDivisors \ s, Finset.sdiff_subset, ?_⟩
  have tot := Finset.sum_sdiff (f := fun d : ℕ => d) sub
  rw [sum] at tot
  change (∑ d ∈ N.properDivisors \ s, d) = N
  change (∑ d ∈ N.properDivisors \ s, d) + E = ∑ d ∈ N.properDivisors, d at tot
  unfold E at tot
  omega
