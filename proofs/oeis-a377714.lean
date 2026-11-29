import OMAStatements.S_oeis_a377714

namespace A9

open OMA.S_oeis_a377714 PowerSeries

def gS : ZMod 4 × ZMod 2 := (1, 0)
def gT : ZMod 4 × ZMod 2 := (0, 1)
def z00 : ZMod 4 × ZMod 2 := 0
def z20 : ZMod 4 × ZMod 2 := (2, 0)
def z11 : ZMod 4 × ZMod 2 := (1, 1)
def z31 : ZMod 4 × ZMod 2 := (3, 1)

/-- Number of words of length `m` whose letters sum to `r`. -/
def c (m : ℕ) (r : ZMod 4 × ZMod 2) : ℕ :=
  (Finset.univ.filter (fun w : Fin m → Fin 2 => ∑ i, gen (w i) = r)).card

lemma c_sum (m : ℕ) (r : ZMod 4 × ZMod 2) :
    c m r = ∑ w : Fin m → Fin 2, if ∑ i, gen (w i) = r then 1 else 0 :=
  Finset.card_filter _ _

lemma a_eq (n : ℕ) : a n = c (2 * n) z00 := rfl

lemma gen_zero : gen 0 = gS := by
  first | rfl | simp [gen, gS]

lemma gen_one : gen 1 = gT := by
  first | rfl | simp [gen, gT]

lemma c_zero (r : ZMod 4 × ZMod 2) :
    c 0 r = if (0 : ZMod 4 × ZMod 2) = r then 1 else 0 := by
  rw [c_sum]
  first
    | (rw [Fintype.sum_unique, Fin.sum_univ_zero])
    | simp [Fin.sum_univ_zero]

lemma key (m : ℕ) (F : (Fin (m + 1) → Fin 2) → ℕ) :
    ∑ w, F w = ∑ w : Fin m → Fin 2, F (Fin.cons (0 : Fin 2) w : Fin (m + 1) → Fin 2)
      + ∑ w : Fin m → Fin 2, F (Fin.cons (1 : Fin 2) w : Fin (m + 1) → Fin 2) := by
  have e := (Fin.consEquiv (fun _ : Fin (m + 1) => Fin 2)).sum_comp F
  rw [Fintype.sum_prod_type, Fin.sum_univ_two] at e
  exact e.symm

lemma c_succ (m : ℕ) (r : ZMod 4 × ZMod 2) :
    c (m + 1) r = c m (r - gS) + c m (r - gT) := by
  have hs0 : ∀ w : Fin m → Fin 2,
      (∑ i, gen ((Fin.cons (0 : Fin 2) w : Fin (m + 1) → Fin 2) i) = r) ↔
        (∑ i, gen (w i) = r - gS) := by
    intro w
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [gen_zero]
    exact eq_sub_iff_add_eq'.symm
  have hs1 : ∀ w : Fin m → Fin 2,
      (∑ i, gen ((Fin.cons (1 : Fin 2) w : Fin (m + 1) → Fin 2) i) = r) ↔
        (∑ i, gen (w i) = r - gT) := by
    intro w
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [gen_one]
    exact eq_sub_iff_add_eq'.symm
  have k1 := key m (fun w => if ∑ i, gen (w i) = r then 1 else 0)
  have A0 : (∑ w : Fin m → Fin 2,
      if ∑ i, gen ((Fin.cons (0 : Fin 2) w : Fin (m + 1) → Fin 2) i) = r then (1 : ℕ) else 0)
      = ∑ w : Fin m → Fin 2, if ∑ i, gen (w i) = r - gS then (1 : ℕ) else 0 :=
    Finset.sum_congr rfl (fun w _ => if_congr (hs0 w) rfl rfl)
  have A1 : (∑ w : Fin m → Fin 2,
      if ∑ i, gen ((Fin.cons (1 : Fin 2) w : Fin (m + 1) → Fin 2) i) = r then (1 : ℕ) else 0)
      = ∑ w : Fin m → Fin 2, if ∑ i, gen (w i) = r - gT then (1 : ℕ) else 0 :=
    Finset.sum_congr rfl (fun w _ => if_congr (hs1 w) rfl rfl)
  rw [c_sum, c_sum, c_sum]
  exact k1.trans (congrArg₂ (fun x y : ℕ => x + y) A0 A1)

lemma step2 (n n' : ℕ) (hn : n' = n + 1) (r r1 r2 r3 r4 : ZMod 4 × ZMod 2)
    (h1 : r - gS - gS = r1) (h2 : r - gS - gT = r2)
    (h3 : r - gT - gS = r3) (h4 : r - gT - gT = r4) :
    c (2 * n') r = c (2 * n) r1 + c (2 * n) r2 + (c (2 * n) r3 + c (2 * n) r4) := by
  subst hn h1 h2 h3 h4
  have e : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
  rw [e]
  have a1 := c_succ (2 * n + 1) r
  have a2 := c_succ (2 * n) (r - gS)
  have a3 := c_succ (2 * n) (r - gT)
  omega

lemma st (n n' : ℕ) (hn : n' = n + 1) :
    c (2 * n') z00 = c (2 * n) z20 + c (2 * n) z31 + (c (2 * n) z31 + c (2 * n) z00) ∧
    c (2 * n') z20 = c (2 * n) z00 + c (2 * n) z11 + (c (2 * n) z11 + c (2 * n) z20) ∧
    c (2 * n') z11 = c (2 * n) z31 + c (2 * n) z00 + (c (2 * n) z00 + c (2 * n) z11) ∧
    c (2 * n') z31 = c (2 * n) z11 + c (2 * n) z20 + (c (2 * n) z20 + c (2 * n) z31) :=
  ⟨step2 n n' hn z00 z20 z31 z31 z00 (by decide) (by decide) (by decide) (by decide),
   step2 n n' hn z20 z00 z11 z11 z20 (by decide) (by decide) (by decide) (by decide),
   step2 n n' hn z11 z31 z00 z00 z11 (by decide) (by decide) (by decide) (by decide),
   step2 n n' hn z31 z11 z20 z20 z31 (by decide) (by decide) (by decide) (by decide)⟩

lemma arec (k : ℕ) :
    (a (k + 4) : ℤ) = 4 * a (k + 3) - 4 * a (k + 2) + 16 * a (k + 1) := by
  obtain ⟨p1, q1, u1, v1⟩ := st k (k + 1) (by omega)
  obtain ⟨p2, q2, u2, v2⟩ := st (k + 1) (k + 2) (by omega)
  obtain ⟨p3, q3, u3, v3⟩ := st (k + 2) (k + 3) (by omega)
  obtain ⟨p4, q4, u4, v4⟩ := st (k + 3) (k + 4) (by omega)
  have e1 := a_eq (k + 1)
  have e2 := a_eq (k + 2)
  have e3 := a_eq (k + 3)
  have e4 := a_eq (k + 4)
  omega

lemma arec' (n : ℕ) (hn : 3 < n) :
    (a n : ℤ) = 4 * a (n - 1) - 4 * a (n - 2) + 16 * a (n - 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have e1 : k + 4 - 1 = k + 3 := by omega
  have e2 : k + 4 - 2 = k + 2 := by omega
  have e3 : k + 4 - 3 = k + 1 := by omega
  rw [e1, e2, e3]
  exact arec k

lemma vals : a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 16 := by
  have n1 : ¬ ((0 : ZMod 4 × ZMod 2) = z20) := by decide
  have n2 : ¬ ((0 : ZMod 4 × ZMod 2) = z11) := by decide
  have n3 : ¬ ((0 : ZMod 4 × ZMod 2) = z31) := by decide
  have b0 : c (2 * 0) z00 = 1 := (c_zero z00).trans (if_pos rfl)
  have b1 : c (2 * 0) z20 = 0 := (c_zero z20).trans (if_neg n1)
  have b2 : c (2 * 0) z11 = 0 := (c_zero z11).trans (if_neg n2)
  have b3 : c (2 * 0) z31 = 0 := (c_zero z31).trans (if_neg n3)
  obtain ⟨p1, q1, u1, v1⟩ := st 0 1 (by omega)
  obtain ⟨p2, q2, u2, v2⟩ := st 1 2 (by omega)
  obtain ⟨p3, q3, u3, v3⟩ := st 2 3 (by omega)
  have e0 := a_eq 0
  have e1 := a_eq 1
  have e2 := a_eq 2
  have e3 := a_eq 3
  omega

lemma gf : PowerSeries.mk (fun n => (a n : ℤ)) * ((4 * X - 1) * (4 * X ^ 2 + 1)) =
    4 * X ^ 3 - 2 * X ^ 2 + 3 * X - 1 := by
  obtain ⟨a0, a1, a2, a3⟩ := vals
  have hL : ∀ A : PowerSeries ℤ, A * ((4 * X - 1) * (4 * X ^ 2 + 1)) =
      C (16 : ℤ) * (X ^ 3 * A) - C (4 : ℤ) * (X ^ 2 * A) + C (4 : ℤ) * (X ^ 1 * A) - A := by
    intro A
    simp only [map_ofNat]
    ring
  have hR : (4 * X ^ 3 - 2 * X ^ 2 + 3 * X - 1 : PowerSeries ℤ) =
      C (4 : ℤ) * X ^ 3 - C (2 : ℤ) * X ^ 2 + C (3 : ℤ) * X ^ 1 - 1 := by
    simp only [map_ofNat]
    ring
  rw [hL, hR]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_mk, coeff_one]
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ 3 < n) with h | h | h | h | h
  · subst h
    first
      | (split_ifs <;> omega)
      | norm_num [a0, a1, a2, a3]
  · subst h
    have f0 : a (1 - 1) = 1 := a0
    first
      | (split_ifs <;> omega)
      | norm_num [a0, a1, a2, a3]
  · subst h
    have f0 : a (2 - 2) = 1 := a0
    have f1 : a (2 - 1) = 1 := a1
    first
      | (split_ifs <;> omega)
      | norm_num [a0, a1, a2, a3]
  · subst h
    have f0 : a (3 - 3) = 1 := a0
    have f1 : a (3 - 2) = 1 := a1
    have f2 : a (3 - 1) = 2 := a2
    first
      | (split_ifs <;> omega)
      | norm_num [a0, a1, a2, a3]
  · have hr := arec' n h
    first
      | (split_ifs <;> omega)
      | (simp only [if_pos (show 3 ≤ n by omega), if_pos (show 2 ≤ n by omega),
          if_pos (show 1 ≤ n by omega), if_neg (show ¬ n = 3 by omega),
          if_neg (show ¬ n = 2 by omega), if_neg (show ¬ n = 1 by omega),
          if_neg (show ¬ n = 0 by omega)]; omega)

end A9

theorem OMA.solution : type_of% @OMA.S_oeis_a377714.main :=
  ⟨A9.arec', A9.gf⟩
