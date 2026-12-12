import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R3.H2.R1.H1.R1.H4.R1.H2.R1.H2.R1.H3: hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R3.H2.R1.H1.R1.H4.R1.H2.R1.H2.R1
-- Credit: @Smart-turtle
-- H3 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3,2,true),(7,3,false),(11,1,true),(19,1,true),(31,1,false),(859,1,false)] 861 3 (10^21)


namespace W470

private theorem slotsDiv {slots : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs) :
    (slots.map fun s => s.1 ^ s.2.1).prod ∣ (xs.map fun (p,e) => p ^ e).prod := by
  induction h with
  | nil => exact dvd_refl _
  | @cons s x _ _ hs _ ih =>
    simp only [List.map_cons, List.prod_cons]
    apply Nat.mul_dvd_mul _ ih
    rw [hs.2.1]
    exact Nat.pow_dvd_pow _ hs.2.2.1

theorem extract (xs ys : List (ℕ × ℕ))
    (h : List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        ([(3,2,true),(7,3,false),(11,1,true),(19,1,true),(31,1,false),(859,1,false)] :
          List (ℕ × ℕ × Bool)) xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) 861) ∧ ys.length = 3) :
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    ∃ x y z : ℕ, 861 ≤ x ∧ x < y ∧ y < z ∧ x.Prime ∧ y.Prime ∧
      17180578107 * x * y * z ∣ n := by
  obtain ⟨hx, hy, len⟩ := h
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp len
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨start, _, px, _, ex, xy, _, py, _, ey, yz, _, _, _, ez, _⟩ := hy
  have base : 17180578107 ∣ (xs.map fun (p,e) => p ^ e).prod := slotsDiv hx
  have power (p e : ℕ) (he : 0 < e) : p ∣ p ^ e := by
    simpa only [pow_one] using Nat.pow_dvd_pow p (show 1 ≤ e from he)
  refine ⟨x.1, y.1, z.1, start, by omega, by omega, px, py, ?_⟩
  rw [List.map_append, List.prod_append]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  exact Nat.mul_dvd_mul base (Nat.mul_dvd_mul (power _ _ ex)
    (Nat.mul_dvd_mul (power _ _ ey) (power _ _ ez)))

end W470

namespace W470

private theorem boundOfThreshold {B S D delta x y z : ℕ}
    (cap : 10^21 ≤ B*D^3) (gap : 2*B = S + delta) (margin : delta*D < 2*S)
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) (h : B*x*y*z < 10^21) :
    2*(B*x*y) < S*(x+1)*(y+1) := by
  have prod : x*y*z < D^3 := by
    by_contra! hn
    linarith only [cap, h, Nat.mul_le_mul_left B hn]
  have small : x*y < D^2 := by
    have upper : (x*y)^3 ≤ (x*y*z)^2 := by
      have hz : x*y ≤ z^2 := by
        rw [pow_two]
        exact Nat.mul_le_mul (by omega) hyz.le
      linarith only [Nat.mul_le_mul_left ((x*y)^2) hz]
    by_contra! hn
    have lt : (x*y*z)^2 < (D^3)^2 := Nat.pow_lt_pow_left prod (by decide)
    linarith only [upper, lt, Nat.pow_le_pow_left hn 3]
  have avg : 2*(x*y) ≤ D*(x+y) := by
    by_cases hs : x+y ≤ 2*D
    · have diff : 4*(x*y) ≤ (x+y)^2 := by
        nlinarith [sq_nonneg ((y : ℤ) - x)]
      linarith only [diff, Nat.mul_le_mul_right (x+y) hs]
    · linarith only [Nat.mul_le_mul_left D (le_of_not_ge hs), small]
  linarith only [Nat.mul_le_mul_left delta avg,
    Nat.mul_lt_mul_of_pos_right margin (show 0 < x+y by omega),
    congrArg (· * (x*y)) gap, Nat.zero_le S]

theorem bound {x y z : ℕ} (hx : 861 ≤ x) (hxy : x < y) (hyz : y < z)
    (h : 17180578107*x*y*z < 10^21) :
    2*(17180578107*x*y) < 34344960000*(x+1)*(y+1) := by
  exact boundOfThreshold (D := 3876) (delta := 16196214) (by decide) (by decide)
    (by decide) (by omega) hxy hyz h

end W470

namespace W470

open ArithmeticFunction

private theorem sigmaPrime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self,
    Nat.sum_properDivisors_eq_one_iff_prime.mpr hp, Nat.add_comm]

private theorem sigmaBase : sigma 1 17180578107 = 34344960000 := by
  rw [show (17180578107 : ℕ) = 3^2*7^3*11*19*31*859 by decide,
    isMultiplicative_sigma.map_mul_of_coprime
      (show Nat.Coprime (3^2*7^3*11*19*31) 859 by decide),
    isMultiplicative_sigma.map_mul_of_coprime
      (show Nat.Coprime (3^2*7^3*11*19) 31 by decide),
    isMultiplicative_sigma.map_mul_of_coprime
      (show Nat.Coprime (3^2*7^3*11) 19 by decide),
    isMultiplicative_sigma.map_mul_of_coprime
      (show Nat.Coprime (3^2*7^3) 11 by decide),
    isMultiplicative_sigma.map_mul_of_coprime
      (show Nat.Coprime (3^2) (7^3) by decide),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 7),
    sigmaPrime (by decide : Nat.Prime 11),
    sigmaPrime (by decide : Nat.Prime 19),
    sigmaPrime (by decide : Nat.Prime 31),
    sigmaPrime (by norm_num : Nat.Prime 859)]
  decide +kernel

private theorem coprimeBase {p : ℕ} (hp : 861 ≤ p) (pp : p.Prime) :
    Nat.Coprime 17180578107 p := by
  have aux (d : ℕ) (hd : 0 < d) (hl : d ≤ 859) : Nat.Coprime d p :=
    (Nat.coprime_of_lt_prime hd.ne' (by omega) pp).symm
  rw [show (17180578107 : ℕ) = 3^2*7^3*11*19*31*859 by decide]
  repeat' first | apply Nat.Coprime.mul_left | exact aux _ (by decide) (by decide)

theorem sigmaBound {x y : ℕ} (hx : 861 ≤ x) (hxy : x < y) (px : x.Prime) (py : y.Prime)
    (h : 2*(17180578107*x*y) < 34344960000*(x+1)*(y+1)) :
    ¬ (17180578107*x*y).Deficient := by
  have cy := (coprimeBase (by omega : 861 ≤ y) py).mul_left
    (Nat.coprime_of_lt_prime px.ne_zero hxy py).symm
  have hs : sigma 1 (17180578107*x*y) = 34344960000*(x+1)*(y+1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime cy,
      isMultiplicative_sigma.map_mul_of_coprime (coprimeBase hx px),
      sigmaBase, sigmaPrime px, sigmaPrime py]
  rw [← hs, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, two_mul] at h
  exact (Nat.lt_of_add_lt_add_right h).not_ge ∘ Nat.le_of_lt

end W470

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro xs ys h _ n hn hw hdef
  obtain ⟨x,y,z,hx,hxy,hyz,px,py,dvd⟩ := W470.extract xs ys h
  have le : 17180578107*x*y*z ≤ n := Nat.le_of_dvd hw.1.pos dvd
  have lt : 17180578107*x*y < n := by
    have hp : 0 < 17180578107*x*y := Nat.mul_pos (Nat.mul_pos (by decide) px.pos) py.pos
    apply lt_of_lt_of_le _ le
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (show 1 < z by omega) hp
  exact W470.sigmaBound hx hxy px py (W470.bound hx hxy hyz (le.trans_lt hn))
    (hdef _ (Nat.mem_properDivisors.mpr ⟨(dvd_mul_right _ z).trans dvd,lt⟩))
