import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H3: hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R4.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1
-- Credit: @Smart-turtle
-- H3 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, false), (31, 1, false), (47, 1, false), (439, 1, false)] 441 2 (10 ^ 21)


namespace W439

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
          (47,1,false),(439,1,false)] : List (ℕ × ℕ × Bool)) xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 441) ∧ ys.length = 2) :
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    ∃ x y : ℕ, 441 ≤ x ∧ x < y ∧ x.Prime ∧ y.Prime ∧ 54505473945*x*y ∣ n ∧
      (n ≠ 54505473945*x*y → 23*(54505473945*x*y) ≤ n) := by
  obtain ⟨hx, hy, len⟩ := h
  obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp len
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨start, _, px, _, ex, xy, _, py, _, ey, _⟩ := hy
  have base : Scaled 54505473945 (xs.map fun (p,e) => p ^ e).prod :=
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

end W439

namespace W439

open ArithmeticFunction

private theorem sigmaPrime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_properDivisors_eq_one_iff_prime.mpr hp, Nat.add_comm]

theorem sigmaBase : sigma 1 54505473945 = 108999475200 := by
  rw [show (54505473945 : ℕ) = 3*5*13*19*23*31*47*439 by decide,
    isMultiplicative_sigma.map_mul_of_coprime
      (show Nat.Coprime (3*5*13*19*23*31*47) 439 by decide),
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
    sigmaPrime (by norm_num : Nat.Prime 439)]
  decide +kernel

private theorem coprimeBase {p : ℕ} (hp : 441 ≤ p) (pp : p.Prime) :
    Nat.Coprime 54505473945 p := by
  have aux (d : ℕ) (hd : 0 < d) (hl : d ≤ 439) : Nat.Coprime d p :=
    (Nat.coprime_of_lt_prime hd.ne' (by omega) pp).symm
  rw [show (54505473945 : ℕ) = 3*5*13*19*23*31*47*439 by decide]
  repeat' first | apply Nat.Coprime.mul_left | exact aux _ (by decide) (by decide)

private theorem sigmaOne {x : ℕ} (hx : 441 ≤ x) (px : x.Prime) :
    sigma 1 (54505473945*x) = 108999475200*(x+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (coprimeBase hx px),
    sigmaBase, sigmaPrime px]

theorem lower {x : ℕ} (hx : 441 ≤ x) (px : x.Prime) (hd : (54505473945*x).Deficient) :
    9503 ≤ x := by
  have hs := sigmaOne hx px
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
  unfold Nat.Deficient at hd
  have h : 9501 ≤ x := by omega
  by_contra! small
  rcases (show x = 9501 ∨ x = 9502 by omega) with rfl | rfl <;> norm_num at px

theorem sigmaAll {x y : ℕ} (hx : 441 ≤ x) (hxy : x < y) (px : x.Prime) (py : y.Prime) :
    sigma 1 (54505473945*x*y) = 108999475200*(x+1)*(y+1) := by
  have cy := (coprimeBase (by omega : 441 ≤ y) py).mul_left
    (Nat.coprime_of_lt_prime px.ne_zero hxy py).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime cy, sigmaOne hx px, sigmaPrime py]

end W439

namespace W439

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

-- If the excess is 30 then (382423*x - 3633315840) divides the constant below.
private def admissible (x : ℕ) : Bool :=
  13202373456738003497 % (382423*x - 3633315840) != 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem checked :
    scan 98 (fun i => scan 98 (fun j => admissible (9503 + (98*i+j)))) = true := by
  decide +kernel

private theorem excludeThirty {x y : ℕ} (hx : 9503 ≤ x) (hy : x < y)
    (hu : x < 19002)
    (eq : 108999475200*(x+1)*(y+1) = 2*(54505473945*x*y)+30) : False := by
  let a := 382423*x - 3633315840
  let b := 382423*y - 3633315840
  have lo : 3633315840 ≤ 382423*x :=
    le_trans (by decide : 3633315840 ≤ 382423*9503) (Nat.mul_le_mul_left _ hx)
  have ha : a + 3633315840 = 382423*x := Nat.sub_add_cancel lo
  have hb : b + 3633315840 = 382423*y :=
    Nat.sub_add_cancel (lo.trans (Nat.mul_le_mul_left _ hy.le))
  have key : 13202373456738003497 = a*b := by
    have e := congrArg₂ (· * ·) ha hb
    nlinarith only [ha, hb, e, eq]
  have test := scan_ok (scan_ok checked (show (x-9503)/98 < 98 by omega))
    (show (x-9503)%98 < 98 by omega)
  rw [show 9503 + (98*((x-9503)/98)+(x-9503)%98) = x by omega] at test
  have bad : 13202373456738003497 % a = 0 := Nat.mod_eq_zero_of_dvd ⟨b,key⟩
  change (13202373456738003497 % a != 0) = true at test
  simp [bad] at test

theorem excess {x y E : ℕ} (hx : 9503 ≤ x) (hxy : x<y) (_h : 54505473945*x*y < 10^21)
    (ep : 0<E) (he : 108999475200*(x+1)*(y+1)=2*(54505473945*x*y)+E) :
    31 ≤ E ∧ E+31 ≤ (108999475200-54505473945)*(1+x+y) := by
  constructor
  · have hu : x < 19002 := by
      by_contra! high
      have low := Nat.mul_le_mul_right y high
      have succ : x+1 ≤ y := hxy
      nlinarith only [low, succ, he, ep]
    by_contra! small
    have thirty : E = 30 := by
      have left : 30 ∣ 108999475200*(x+1)*(y+1) :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 30 ∣ 108999475200) _) _
      rw [he] at left
      have right : 30 ∣ 2*(54505473945*x*y) := by
        rw [← mul_assoc, ← mul_assoc]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 30 ∣ 2*54505473945) _) _
      have dv := (Nat.dvd_add_right right).mp left
      clear he left right
      omega
    exact excludeThirty hx hxy hu (thirty ▸ he)
  · have large := Nat.mul_le_mul_right y hx
    norm_num
    nlinarith only [large, he, hxy, hx]

end W439
namespace W439

private theorem digit {M x e : ℕ} (hx : 0<x) (hm : 32*x+62 ≤ M)
    (hl : 31≤e) (hh : e+31≤M+x*54494001255) :
    ∃ a b : ℕ, (31 ≤ a ∧ a+31 ≤ M) ∧
    (b=0 ∨ (31≤b ∧ b+31≤54494001255) ∨ b=54494001255) ∧ e=a+x*b := by
  by_cases h : e+31≤M
  · exact ⟨e,0,⟨hl,h⟩,Or.inl rfl,by simp⟩
  by_cases g : x*54494001255+31 ≤ e
  · exact ⟨e-x*54494001255,54494001255,by omega,by omega,by omega⟩
  let b := min ((e-31)/x) 54494001224
  have lo : 31 ≤ b := le_min ((Nat.le_div_iff_mul_le hx).mpr (by omega)) (by decide)
  have hi : b ≤ 54494001224 := min_le_right _ _
  have le : x*b ≤ e-31 := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hx).mp (min_le_left _ _)
  have lb : e ≤ x*b+31*x+31 := by
    rcases min_choice ((e-31)/x) 54494001224 with h1|h1
    · have he := Nat.mod_add_div (e-31) x
      have hmod := Nat.mod_lt (e-31) hx
      unfold b
      rw [h1]
      omega
    · unfold b
      rw [h1]
      omega
  exact ⟨e-x*b,b,by omega,by omega,by omega⟩

theorem digits {x y e : ℕ} (hx : 0<x) (hxy : x<y) (hy : y ≤ 3000000)
    (hl : 31≤e) (hh : e+31≤54494001255*(1+x+y)) :
    ∃ a b c : ℕ, (a=0 ∨ (31≤a ∧ a+31≤54494001255) ∨ a=54494001255) ∧
      (b=0 ∨ (31≤b ∧ b+31≤54494001255) ∨ b=54494001255) ∧
      (c=0 ∨ (31≤c ∧ c+31≤54494001255) ∨ c=54494001255) ∧ e=a+x*b+y*c := by
  obtain ⟨d,c,hd,hc,ec⟩ := digit (M:=54494001255+x*54494001255) (hx.trans hxy)
    (by omega) hl (by omega)
  obtain ⟨a,b,ha,hb,eb⟩ := digit (M:=54494001255) hx (by omega) hd.1 hd.2
  exact ⟨a,b,c,Or.inr (Or.inl ha),hb,hc,by rw [ec, eb]⟩
end W439

namespace W439

private theorem baseCoprimeTail {p : ℕ} (hp : 441 ≤ p) (pp : p.Prime) :
    Nat.Coprime 54505473945 p := by
  have aux (d : ℕ) (hd : 0 < d) (hl : d ≤ 439) : Nat.Coprime d p :=
    (Nat.coprime_of_lt_prime hd.ne' (by omega) pp).symm
  rw [show (54505473945 : ℕ) = 3*5*13*19*23*31*47*439 by decide]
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

theorem combine {x y a b c : ℕ} (hx : 441 ≤ x) (hxy : x < y) (px : x.Prime) (py : y.Prime)
    (ha : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 54505473945 ∧ ∑ i ∈ s, i = a)
    (hb : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 54505473945 ∧ ∑ i ∈ s, i = b)
    (hc : ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 54505473945 ∧ ∑ i ∈ s, i = c) :
    ∃ s : Finset ℕ, s ⊆ Nat.properDivisors (54505473945*x*y) ∧
      ∑ i ∈ s, i = a + x*b + y*c := by
  have pos : 0 < (54505473945 : ℕ) := by decide
  have ab := appendScaled pos (dvd_refl _) px (baseCoprimeTail hx px) ha hb
  have cy := (baseCoprimeTail (by omega : 441 ≤ y) py).mul_left
    (Nat.coprime_of_lt_prime px.ne_zero hxy py).symm
  exact appendScaled (Nat.mul_pos pos px.pos) (dvd_mul_right _ x) py cy ab hc

end W439

namespace W439

theorem noExtra {k : ℕ} (hk : 2 ≤ k) (hu : k ≤ 203)
    (hs : ArithmeticFunction.sigma 1 54505473945 = 108999475200) :
    ¬ (54505473945*k).Deficient := by
  have check : ∀ i : Fin 204, 2 ≤ i.val →
      let d := if i.val ∣ 54505473945 then 54505473945 / i.val.minFac else 54505473945
      d ∣ 54505473945 ∧ ¬ i.val ∣ d ∧ 11472690 * i.val < d := by
    decide +kernel
  let d := if k ∣ 54505473945 then 54505473945 / k.minFac else 54505473945
  have hd : d ∣ 54505473945 ∧ ¬ k ∣ d ∧ 11472690 * k < d :=
    check ⟨k, by omega⟩ hk
  let s := (54505473945 : ℕ).properDivisors.image (k * ·)
  have fresh : d ∉ s := by
    intro h
    obtain ⟨i, _, eq⟩ := Finset.mem_image.mp h
    exact hd.2.1 ⟨i, eq.symm⟩
  have sub : insert d s ⊆ (54505473945*k).properDivisors := by
    intro v hv
    apply Nat.mem_properDivisors.mpr
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact ⟨hd.1.trans (dvd_mul_right _ _),
        (Nat.le_of_dvd (by decide) hd.1).trans_lt (by omega)⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨dv, lt⟩ := Nat.mem_properDivisors.mp hi
      rw [Nat.mul_comm k i]
      exact ⟨Nat.mul_dvd_mul dv (dvd_refl k), Nat.mul_lt_mul_of_pos_right lt (by omega)⟩
  have sum : ∑ i ∈ s, i = k * 54494001255 := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
    have sumBase : ∑ i ∈ (54505473945 : ℕ).properDivisors, i = 54494001255 := by
      apply Nat.add_right_cancel (m := 54505473945)
      exact hs
    unfold s
    rw [Finset.sum_image, ← Finset.mul_sum, sumBase]
    intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) h
  have total := Finset.sum_le_sum_of_subset (f := fun v : ℕ => v) sub
  rw [Finset.sum_insert fresh, sum] at total
  rw [Nat.mul_comm k 54494001255] at total
  unfold Nat.Deficient
  omega

end W439

namespace W439

private def reachable (lim e : ℕ) : Prop :=
  ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 54505473945 ∧
    (∀ i ∈ s, i ≤ lim) ∧ ∑ i ∈ s, i = e

private theorem addDivisor {lim e d : ℕ} (h : reachable lim e) (lt : lim < d)
    (hd : 54505473945 % d = 0) (hs : d < 54505473945) : reachable d (d+e) := by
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
  | d :: ds => decide (0 < d ∧ d ≤ lim ∧ 54505473945 % d = 0) && validSeed (d-1) ds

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
  | [] => decide (t = 54494001255)
  | d :: ds => decide (lo < d ∧ d < 54505473945 ∧ 54505473945 % d = 0 ∧ d+61 ≤ t) &&
      grow d (d+t) ds

private theorem growSound {lo t : ℕ} {ds : List ℕ} (h : covered lo t)
    (hg : grow lo t ds = true) : ∃ lim, covered lim 54494001255 := by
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
  155, 195, 235, 247, 285, 299, 345, 403, 437,
  439, 465, 589, 611, 705, 713, 741, 893, 897,
  1081, 1209, 1235, 1311, 1317, 1457, 1495, 1767, 1833,
  2015, 2139, 2185, 2195, 2679, 2945, 3055, 3243, 3565,
  3705, 4371, 4465, 4485, 5405, 5681, 5707, 6045, 6555,
  6585, 7285, 7657, 8341, 8835, 9165, 9269, 10097, 10695,
  11609, 13395, 13547, 13609, 14053, 16215, 17043, 17121, 18941,
  20539, 20633, 21855, 22971, 25023, 27683, 27807, 28405, 28535,
  30291, 33511, 34827, 38285, 40641, 40827, 41705, 42159, 46345,
  50485, 56823, 58045, 61617, 61899, 67735, 68045, 70265, 83049,
  85215, 85605, 94705, 100533, 102695, 103165, 108433, 114855, 125115,
  131261, 138415, 139035, 151455, 167555, 174135, 176111, 176917, 191843,
  203205, 204135, 210795, 258571, 267007, 268229, 284115, 308085, 309495,
  313007, 325299, 359879, 392027, 393783, 415245, 435643, 474559, 502665,
  528333, 530751, 542165, 575529, 636709, 639623, 656305, 775713, 801021,
  804687, 880555, 884585, 939021, 959215, 1079637, 1176081, 1292855, 1306929,
  1335035, 1341145, 1423677, 1565035, 1626495, 1799395, 1910127, 1918869, 1960135,
  1968915, 2178215, 2372795, 2493959, 2641665, 2653755, 2877645, 3183545, 3198115,
  3361423, 3878565, 4005105, 4023435, 4069091, 4695105, 5096351, 5398185, 5880405,
  5947133, 6169267, 6534645, 7118385, 7481877, 8277217, 8315099, 9016621, 9550635,
  9594345, 10084269, 12152837, 12207273, 12469795, 14711329, 15289053, 16807115, 17841399,
  18507801, 20345455, 24831651, 24945297, 25481755, 27049863, 29735665, 30846335, 36458511,
  37409385, 41386085, 41575495, 44133987, 45083105, 50421345, 60764185, 61036365, 73556645,
  76445265, 77312729, 89206995, 92539005, 117216073, 124158255, 124726485, 135249315, 157986881,
  182292555, 191247277, 220669935, 231938187, 279515251, 351648219, 386563645, 473960643, 573741831,
  586080365, 789934405, 838545753, 956236385, 1159690935, 1397576255, 1758241095, 2369803215, 2868709155,
  3633698263, 4192728765, 10901094789, 18168491315]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem baseCover (e : ℕ) (h : e=0 ∨ (31≤e ∧ e+31≤54494001255) ∨ e=54494001255) :
    ∃ s : Finset ℕ, s ⊆ Nat.properDivisors 54505473945 ∧ ∑ i ∈ s, i = e := by
  obtain ⟨_, all⟩ := growSound initialCover
    (by decide +kernel : grow 31 110 tailDivisors = true)
  obtain ⟨s, sup, _, eq⟩ := all e h
  exact ⟨s, sup, eq⟩

end W439

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro xs ys h _ n hn hw hdef
  obtain ⟨x,y,hx,hxy,px,py,dvd,big⟩ := W439.extract xs ys h
  have le : 54505473945*x*y ≤ n := Nat.le_of_dvd hw.1.pos dvd
  have lt : 54505473945*x < n := by
    have hp : 0 < 54505473945*x := Nat.mul_pos (by decide) px.pos
    apply lt_of_lt_of_le _ le
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (show 1 < y by omega) hp
  have lo := W439.lower hx px (hdef _ (Nat.mem_properDivisors.mpr ⟨(dvd_mul_right _ y).trans dvd,lt⟩))
  have low := Nat.mul_le_mul_right y (Nat.mul_le_mul_left 54505473945 lo)
  have top := le.trans_lt hn
  have hy : y ≤ 3000000 := by omega
  have eq : n=54505473945*x*y := by
    obtain ⟨k,hk⟩ := dvd
    change n = 54505473945*x*y*k at hk
    have kp : 0 < k := Nat.pos_of_dvd_of_pos (show k ∣ n by rw [hk]; exact dvd_mul_left _ _) hw.1.pos
    have up : k ≤ 203 := by
      have l := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 54505473945 (Nat.mul_le_mul lo (lo.trans hxy.le)))
      rw [← mul_assoc 54505473945 x y, ← hk] at l
      omega
    by_cases one : k = 1
    · simpa only [one,mul_one] using hk
    have ed : n=54505473945*k*(x*y) := by rw [hk]; ring
    have lt' : 54505473945*k < n := by
      rw [ed]
      have pos := Nat.mul_pos (show 0 < 54505473945 by decide) kp
      have xy : 1 < x*y := by have := Nat.le_mul_of_pos_right x py.pos; omega
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left xy pos
    exact False.elim (W439.noExtra (by omega : 2 ≤ k) up W439.sigmaBase
      (hdef _ (Nat.mem_properDivisors.mpr ⟨⟨_,ed⟩,lt'⟩)))
  rw [eq] at hw
  let N := 54505473945*x*y
  let E := (∑ d ∈ N.properDivisors, d) - N
  have ab : N < ∑ d ∈ N.properDivisors, d := hw.1
  have ep : 0 < E := Nat.sub_pos_of_lt ab
  have ss := W439.sigmaAll hx hxy px py
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at ss
  have he : 108999475200*(x+1)*(y+1) = 2*N+E := by
    rw [← ss]
    change (∑ d ∈ N.properDivisors, d)+N = _
    unfold E
    omega
  obtain ⟨l,u⟩ := W439.excess lo hxy top ep he
  obtain ⟨a,b,c,ha,hb,hc,e⟩ := W439.digits px.pos hxy hy l u
  obtain ⟨s,sub,sum⟩ := W439.combine hx hxy px py (W439.baseCover a ha)
    (W439.baseCover b hb) (W439.baseCover c hc)
  rw [← e] at sum
  apply hw.2
  refine ⟨hw.1.pos, N.properDivisors \ s, Finset.sdiff_subset, ?_⟩
  have tot := Finset.sum_sdiff (f := fun d : ℕ => d) sub
  rw [sum] at tot
  change (∑ d ∈ N.properDivisors \ s, d) = N
  change (∑ d ∈ N.properDivisors \ s, d) + E = ∑ d ∈ N.properDivisors, d at tot
  unfold E at tot
  omega
