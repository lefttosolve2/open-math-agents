import OMAStatements.S_mo_267818

/-!
Disproof of the claimed equivalence, on the smallest torus `d = 1`, `L = 2`, with `J = 1` and
`β = 1/16`.

The torus has the two points `0` and `u = 1`, which are adjacent. The character `χ(u, ·)` takes
the values `1, -1`, so `energy u = 2` and `energy 0 = 0`. Hence `green 0 u = green u 0 = -1/4`.
Write `c` for the correlation of the two spins; `correlation 0 0 = 1` and `c ≥ -1`.

* The Fourier bound holds: its only instance `p = u` reads `1 - c ≤ 1 / (2 β · 2) = 4`.
* The nearest-neighbour bound fails for `v = 1`: it reads
  `2c ≤ 8 · (-1/2) + (4/2) (1 + c) = 2c - 2`.

So the two bounds are not equivalent for this formalization (the green kernel enters only through
nearest-neighbour values, which are too small at high temperature).
-/

namespace OMA.P_mo_267818

open OMA.S_mo_267818

abbrev T := Torus 1 2

def u : T := fun _ => 1

lemma u_apply (i : Fin 1) : u i = 1 := rfl

lemma cases_T (x : T) : x = 0 ∨ x = u := by
  have h : x 0 = 0 ∨ x 0 = 1 := by
    generalize x 0 = a
    revert a
    decide
  rcases h with h | h
  · left
    funext i
    rw [Subsingleton.elim i 0]
    exact h
  · right
    funext i
    rw [Subsingleton.elim i 0]
    exact h

lemma zero_ne_u : (0 : T) ≠ u := by
  intro h
  have := congrFun h 0
  exact absurd this (by decide)

lemma univ_T : (Finset.univ : Finset T) = {0, u} := by
  ext x
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact cases_T x

lemma sumT {M : Type*} [AddCommMonoid M] (f : T → M) : ∑ x, f x = f 0 + f u := by
  rw [univ_T, Finset.sum_pair zero_ne_u]

lemma axis_eq : (axis (0 : Fin 1) : T) = u := by
  funext i
  rw [Subsingleton.elim i 0]
  simp [axis, u]

lemma adj00 : ¬ adjacent (0 : T) 0 := fun h => h.1 rfl

lemma adjuu : ¬ adjacent u u := fun h => h.1 rfl

lemma adj0u : adjacent (0 : T) u :=
  ⟨zero_ne_u, 0, Or.inl (by rw [axis_eq, zero_add])⟩

lemma adju0 : adjacent u (0 : T) :=
  ⟨zero_ne_u.symm, 0, Or.inr (by rw [axis_eq, zero_add])⟩

lemma psi0 : (ZMod.stdAddChar (N := 2) 0 : ℂ) = 1 := AddChar.map_zero_eq_one _

lemma psi1 : (ZMod.stdAddChar (N := 2) 1 : ℂ) = -1 := by
  have h2 : ZMod.stdAddChar (N := 2) 1 * ZMod.stdAddChar (N := 2) 1 = 1 := by
    rw [← AddChar.map_add_eq_mul]
    have : (1 : ZMod 2) + 1 = 0 := by decide
    rw [this, AddChar.map_zero_eq_one]
  have hne : ZMod.stdAddChar (N := 2) 1 ≠ 1 := by
    intro h1
    have := ZMod.injective_stdAddChar (h1.trans (AddChar.map_zero_eq_one _).symm)
    exact absurd this (by decide)
  have : (ZMod.stdAddChar (N := 2) 1 - 1) * (ZMod.stdAddChar (N := 2) 1 + 1) = 0 := by
    linear_combination h2
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) hne
  · linear_combination h

lemma char_eq (p x : T) : character p x = ZMod.stdAddChar (N := 2) (p 0 * x 0) := by
  simp only [character, Fin.prod_univ_one]

lemma char_u_u : character u u = -1 := by
  rw [char_eq, u_apply, one_mul]
  exact psi1

lemma char_u_0 : character u 0 = 1 := by
  rw [char_eq, Pi.zero_apply, mul_zero]
  exact psi0

lemma char_0_u : character 0 u = 1 := by
  rw [char_eq, Pi.zero_apply, zero_mul]
  exact psi0

lemma energy_eq (J : ℝ) (p : T) : energy J p = J * (1 - (character p u).re) := by
  unfold energy
  rw [sumT, if_neg adj00, if_pos adj0u, zero_add]

lemma energy_u : energy 1 u = 2 := by
  rw [energy_eq, char_u_u]
  norm_num

lemma energy_0 : energy 1 (0 : T) = 0 := by
  rw [energy_eq, char_0_u]
  norm_num

lemma sub_0u : (0 : T) - u = u := by
  funext i
  rw [Subsingleton.elim i 0]
  show (0 : ZMod 2) - 1 = 1
  decide

lemma sub_u0 : u - (0 : T) = u := sub_zero u

lemma green_val (x y : T) (h : x - y = u) : green 1 x y = -1 / 4 := by
  unfold green
  rw [h, sumT, energy_0, energy_u, char_0_u, char_u_u]
  norm_num

lemma Z_pos (J β : ℝ) : 0 < ∑ s : Spins 1 2, weight J β s :=
  Finset.sum_pos (fun s _ => Real.exp_pos _) Finset.univ_nonempty

lemma corr_self (J β : ℝ) (x : T) : correlation J β x x = 1 := by
  unfold correlation
  have : ∀ s : Spins 1 2, ((sign (s x) * sign (s x) : ℤ) : ℝ) * weight J β s = weight J β s := by
    intro s
    cases s x <;> simp [sign]
  simp only [this]
  exact div_self (Z_pos J β).ne'

lemma corr_ge (J β : ℝ) (x y : T) : -1 ≤ correlation J β x y := by
  unfold correlation
  rw [le_div_iff₀ (Z_pos J β), neg_one_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro s _
  have hw : 0 < weight J β s := Real.exp_pos _
  have hs : -1 ≤ ((sign (s x) * sign (s y) : ℤ) : ℝ) := by
    cases s x <;> cases s y <;> simp [sign]
  nlinarith

lemma corr_symm (J β : ℝ) (x y : T) : correlation J β x y = correlation J β y x := by
  unfold correlation
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [mul_comm (sign (s x)) (sign (s y))]

lemma edge_one (F : T → T → ℂ) : edgeForm F (fun _ => 1) = (F 0 u + F u 0).re := by
  unfold edgeForm
  simp only [sumT]
  rw [if_neg adj00, if_pos adj0u, if_pos adju0, if_neg adjuu]
  simp

end OMA.P_mo_267818

open OMA.S_mo_267818 OMA.P_mo_267818 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_267818.main) := by
  intro h
  have hiff := h 1 2 one_pos 1 (1 / 16) one_pos (by norm_num)
  have hc := corr_ge 1 (1 / 16) (0 : T) u
  have h00 := corr_self 1 (1 / 16) (0 : T)
  have hsym := corr_symm 1 (1 / 16) u (0 : T)
  have hfb : fourierBound (d := 1) (L := 2) (1 : ℝ) (1 / 16) := by
    intro p hp
    rcases cases_T p with rfl | rfl
    · exact absurd rfl hp
    rw [sumT, char_u_0, char_u_u, energy_u, h00]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im]
    linarith
  have hnb := hiff.1 hfb (fun _ => 1)
  rw [edge_one, edge_one, green_val 0 u sub_0u, green_val u 0 sub_u0, sumT, sumT, h00, hsym]
    at hnb
  have hn : ‖((1 : ℂ) + 1)‖ = 2 := by norm_num
  rw [hn] at hnb
  simp only [Complex.add_re, Complex.ofReal_re] at hnb
  norm_num at hnb
  linarith
