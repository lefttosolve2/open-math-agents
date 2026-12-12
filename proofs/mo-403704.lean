import OMAStatements.S_mo_403704

namespace OMA.P_mo_403704

open OMA.S_mo_403704

private theorem eval_polyAdd :
    ∀ (p q : List Rat) (x : Rat), eval (polyAdd p q) x = eval p x + eval q x
  | [], q, x => by simp only [polyAdd, eval]; grind
  | a :: p, [], x => by simp only [polyAdd, eval]; grind
  | a :: p, b :: q, x => by
      simp only [polyAdd, eval, eval_polyAdd p q x]
      grind

private theorem eval_polySmul (c : Rat) :
    ∀ (p : List Rat) (x : Rat), eval (polySmul c p) x = c * eval p x
  | [], x => by simp only [polySmul, eval]; grind
  | a :: p, x => by
      simp only [polySmul, eval, eval_polySmul c p x]
      grind

private theorem eval_polyMul :
    ∀ (p q : List Rat) (x : Rat), eval (polyMul p q) x = eval p x * eval q x
  | [], q, x => by simp only [polyMul, eval]; grind
  | a :: p, q, x => by
      simp only [polyMul, eval_polyAdd, eval_polySmul, eval, eval_polyMul p q x]
      grind

private theorem eval_polyShift (s : Rat) :
    ∀ (p : List Rat) (x : Rat), eval (polyShift s p) x = eval p (x + s)
  | [], x => by simp only [polyShift, eval]
  | a :: p, x => by
      simp only [polyShift, eval_polyAdd, eval_polyMul, eval, eval_polyShift s p x]
      grind

private theorem eval_centralDiff (p : List Rat) (x : Rat) :
    eval (centralDiff p) x = eval p (x + 1 / 2) - eval p (x - 1 / 2) := by
  unfold centralDiff
  rw [eval_polyAdd, eval_polySmul, eval_polyShift, eval_polyShift]
  have h1 : x + -1 / 2 = x - 1 / 2 := by grind
  rw [h1]
  grind

private theorem eval_monomial :
    ∀ (n : Nat) (x : Rat), eval (monomial n) x = x ^ n
  | 0, x => by simp only [monomial, eval]; grind
  | n + 1, x => by
      simp only [monomial, eval, eval_monomial n x]
      grind

private theorem eval_derivAux_succ :
    ∀ (k : Nat) (p : List Rat) (x : Rat),
      eval (derivAux (k + 1) p) x = eval (derivAux k p) x + eval p x
  | _, [], _ => by simp only [derivAux, eval]; grind
  | k, a :: p, x => by
      simp only [derivAux, eval, eval_derivAux_succ (k + 1) p x]
      grind

private theorem eval_derivAux_zero :
    ∀ (p : List Rat) (x : Rat), eval (derivAux 0 p) x = x * eval (deriv p) x
  | [], _ => by simp only [derivAux, deriv, eval]; grind
  | _ :: p, x => by simp only [derivAux, deriv, eval]; grind

private theorem eval_deriv_cons (a : Rat) (p : List Rat) (x : Rat) :
    eval (deriv (a :: p)) x = eval p x + x * eval (deriv p) x := by
  change eval (derivAux 1 p) x = eval p x + x * eval (deriv p) x
  rw [eval_derivAux_succ 0 p x, eval_derivAux_zero p x]
  grind

private theorem eval_derivAux_polyAdd :
    ∀ (k : Nat) (p q : List Rat) (x : Rat),
      eval (derivAux k (polyAdd p q)) x = eval (derivAux k p) x + eval (derivAux k q) x
  | _, [], q, _ => by simp only [polyAdd, derivAux, eval]; grind
  | _, a :: p, [], _ => by simp only [polyAdd, derivAux, eval]; grind
  | k, a :: p, b :: q, x => by
      simp only [polyAdd, derivAux, eval, eval_derivAux_polyAdd (k + 1) p q x]
      grind

private theorem eval_deriv_polyAdd :
    ∀ (p q : List Rat) (x : Rat),
      eval (deriv (polyAdd p q)) x = eval (deriv p) x + eval (deriv q) x
  | [], q, _ => by simp only [polyAdd, deriv, eval]; grind
  | a :: p, [], _ => by simp only [polyAdd, deriv, eval]; grind
  | a :: p, b :: q, x => by
      simp only [polyAdd, deriv]
      exact eval_derivAux_polyAdd 1 p q x

private theorem eval_derivAux_polySmul (c : Rat) :
    ∀ (k : Nat) (p : List Rat) (x : Rat),
      eval (derivAux k (polySmul c p)) x = c * eval (derivAux k p) x
  | _, [], _ => by simp only [polySmul, derivAux, eval]; grind
  | k, a :: p, x => by
      simp only [polySmul, derivAux, eval, eval_derivAux_polySmul c (k + 1) p x]
      grind

private theorem eval_deriv_polySmul (c : Rat) :
    ∀ (p : List Rat) (x : Rat),
      eval (deriv (polySmul c p)) x = c * eval (deriv p) x
  | [], _ => by simp only [polySmul, deriv, eval]; grind
  | _ :: p, x => by
      simp only [polySmul, deriv]
      exact eval_derivAux_polySmul c 1 p x

private theorem eval_deriv_polyMul :
    ∀ (p q : List Rat) (x : Rat),
      eval (deriv (polyMul p q)) x =
        eval (deriv p) x * eval q x + eval p x * eval (deriv q) x
  | [], q, _ => by simp only [polyMul, deriv, eval]; grind
  | a :: p, q, x => by
      simp only [polyMul, eval_deriv_polyAdd, eval_deriv_polySmul, eval_deriv_cons,
                 eval_polyMul, eval, eval_deriv_polyMul p q x]
      grind

private theorem eval_deriv_polyShift (s : Rat) :
    ∀ (p : List Rat) (x : Rat),
      eval (deriv (polyShift s p)) x = eval (deriv p) (x + s)
  | [], _ => by simp only [polyShift, deriv, eval]
  | a :: p, x => by
      simp only [polyShift]
      have hd1 : eval (deriv [a]) x = 0 := by simp only [deriv, derivAux, eval]
      have hd2 : eval (deriv [s, 1]) x = 1 := by simp only [deriv, derivAux, eval]; grind
      have he2 : eval [s, 1] x = x + s := by simp only [eval]; grind
      rw [eval_deriv_polyAdd, eval_deriv_polyMul, eval_deriv_polyShift s p x,
          eval_polyShift, hd1, hd2, he2, eval_deriv_cons]
      grind

private theorem eval_deriv_monomial :
    ∀ (n : Nat) (x : Rat),
      eval (deriv (monomial (n + 1))) x = ((n + 1 : Nat) : Rat) * x ^ n
  | 0, x => by simp only [monomial, deriv, derivAux, eval]; grind
  | n + 1, x => by
      have hm : monomial (n + 2) = 0 :: monomial (n + 1) := rfl
      rw [hm, eval_deriv_cons, eval_monomial, eval_deriv_monomial n x]
      grind

private theorem derivAux_antiDerivAux :
    ∀ (k : Nat) (p : List Rat), derivAux (k + 1) (antiDerivAux k p) = p
  | _, [] => rfl
  | k, a :: p => by
      simp only [antiDerivAux, derivAux, derivAux_antiDerivAux (k + 1) p]
      have h : a / ((k + 1 : Nat) : Rat) * ((k + 1 : Nat) : Rat) = a := by grind
      rw [h]

private theorem deriv_antiDeriv (p : List Rat) : deriv (antiDeriv p) = p :=
  derivAux_antiDerivAux 0 p

private theorem antiDerivAux_derivAux :
    ∀ (k : Nat) (p : List Rat), antiDerivAux k (derivAux (k + 1) p) = p
  | _, [] => rfl
  | k, a :: p => by
      simp only [derivAux, antiDerivAux, antiDerivAux_derivAux (k + 1) p]
      have h : a * ((k + 1 : Nat) : Rat) / ((k + 1 : Nat) : Rat) = a := by grind
      rw [h]

private theorem eval_antiDeriv_deriv :
    ∀ (p : List Rat) (x : Rat), eval (antiDeriv (deriv p)) x = eval p x - eval p 0
  | [], _ => by simp only [deriv, antiDeriv, antiDerivAux, eval]; grind
  | a :: p, x => by
      simp only [deriv, antiDeriv, antiDerivAux_derivAux 0 p, eval]
      grind

private theorem antiDerivAux_polyAdd :
    ∀ (k : Nat) (p q : List Rat),
      antiDerivAux k (polyAdd p q) = polyAdd (antiDerivAux k p) (antiDerivAux k q)
  | _, [], _ => rfl
  | _, _ :: _, [] => rfl
  | k, a :: p, b :: q => by
      simp only [polyAdd, antiDerivAux, antiDerivAux_polyAdd (k + 1) p q]
      have h : (a + b) / ((k + 1 : Nat) : Rat) =
          a / ((k + 1 : Nat) : Rat) + b / ((k + 1 : Nat) : Rat) := by grind
      rw [h]

private theorem eval_antiDeriv_polyAdd (p q : List Rat) (x : Rat) :
    eval (antiDeriv (polyAdd p q)) x = eval (antiDeriv p) x + eval (antiDeriv q) x := by
  simp only [antiDeriv, antiDerivAux_polyAdd, eval, eval_polyAdd]
  grind

private theorem antiDerivAux_polySmul (c : Rat) :
    ∀ (k : Nat) (p : List Rat),
      antiDerivAux k (polySmul c p) = polySmul c (antiDerivAux k p)
  | _, [] => rfl
  | k, a :: p => by
      simp only [polySmul, antiDerivAux, antiDerivAux_polySmul c (k + 1) p]
      have h : c * a / ((k + 1 : Nat) : Rat) = c * (a / ((k + 1 : Nat) : Rat)) := by grind
      rw [h]

private theorem eval_antiDeriv_polySmul (c : Rat) (p : List Rat) (x : Rat) :
    eval (antiDeriv (polySmul c p)) x = c * eval (antiDeriv p) x := by
  simp only [antiDeriv, antiDerivAux_polySmul, eval, eval_polySmul]
  grind

private theorem eval_antiDerivAux_monomial :
    ∀ (n k : Nat) (x : Rat),
      eval (antiDerivAux k (monomial n)) x = x ^ n / ((k + n + 1 : Nat) : Rat)
  | 0, k, x => by
      simp only [monomial, antiDerivAux, eval]
      grind
  | n + 1, k, x => by
      simp only [monomial, antiDerivAux, eval, eval_antiDerivAux_monomial n (k + 1) x]
      have h1 : (0 : Rat) / ((k + 1 : Nat) : Rat) = 0 := by grind
      have h2 : k + 1 + n + 1 = k + (n + 1) + 1 := by omega
      rw [h1, h2]
      grind

private theorem eval_antiDeriv_monomial (n : Nat) (x : Rat) :
    eval (antiDeriv (monomial n)) x = x ^ (n + 1) / ((n + 1 : Nat) : Rat) := by
  simp only [antiDeriv, eval, eval_antiDerivAux_monomial n 0 x]
  have h : 0 + n + 1 = n + 1 := by omega
  rw [h]
  grind

private def divLinear (r : Rat) : List Rat → List Rat
  | [] => []
  | [_] => []
  | _ :: b :: p => eval (b :: p) r :: divLinear r (b :: p)

private theorem divLinear_length :
    ∀ (r : Rat) (p : List Rat), (divLinear r p).length = p.length - 1
  | _, [] => rfl
  | _, [_] => rfl
  | r, _ :: b :: p => by
      simp only [divLinear, List.length_cons, divLinear_length r (b :: p)]
      omega

private theorem eval_sub_eval_eq_mul_divLinear (r : Rat) :
    ∀ (p : List Rat) (x : Rat),
      eval p x - eval p r = (x - r) * eval (divLinear r p) x
  | [], _ => by simp only [divLinear, eval]; grind
  | [a], _ => by simp only [divLinear, eval]; grind
  | a :: b :: p, x => by
      have ih := eval_sub_eval_eq_mul_divLinear r (b :: p) x
      simp only [divLinear, eval] at ih ⊢
      grind

private theorem eval_zero_of_nat_roots :
    ∀ (N : Nat) (p : List Rat) (m : Nat),
      p.length ≤ N →
      (∀ (k : Nat), eval p ((m + k : Nat) : Rat) = 0) →
      ∀ (x : Rat), eval p x = 0
  | 0, [], _, _, _, _ => rfl
  | 0, _ :: _, _, hlen, _, _ => by simp at hlen
  | N + 1, [], _, _, _, _ => rfl
  | N + 1, [a], m, _, hroots, x => by
      have h0 := hroots 0
      simp only [eval] at h0 ⊢
      grind
  | N + 1, a :: b :: p, m, hlen, hroots, x => by
      let q := divLinear (m : Rat) (a :: b :: p)
      have hqlen : q.length ≤ N := by
        have hdl : q.length = (a :: b :: p).length - 1 := divLinear_length (m : Rat) (a :: b :: p)
        simp only [List.length_cons] at hlen hdl
        omega
      have hm : eval (a :: b :: p) (m : Rat) = 0 := by
        have h0 := hroots 0
        have heq : ((m + 0 : Nat) : Rat) = (m : Rat) := by grind
        rw [heq] at h0
        exact h0
      have hqroots : ∀ (k : Nat), eval q ((m + 1 + k : Nat) : Rat) = 0 := by
        intro k
        have hk := hroots (k + 1)
        have hfac := eval_sub_eval_eq_mul_divLinear (m : Rat) (a :: b :: p) ((m + 1 + k : Nat) : Rat)
        have heq : ((m + (k + 1) : Nat) : Rat) = ((m + 1 + k : Nat) : Rat) := by grind
        rw [heq] at hk
        rw [hk, hm] at hfac
        have hnz : ((m + 1 + k : Nat) : Rat) - (m : Rat) ≠ 0 := by grind
        grind
      have hqzero := eval_zero_of_nat_roots N q (m + 1) hqlen hqroots x
      have hfac := eval_sub_eval_eq_mul_divLinear (m : Rat) (a :: b :: p) x
      rw [hm, hqzero] at hfac
      grind

private theorem coeffs_zero_of_eval_zero :
    ∀ (p : List Rat), (∀ (x : Rat), eval p x = 0) → ∀ (x : Rat), eval (antiDeriv p) x = 0
  | [], _, _ => by simp only [antiDeriv, antiDerivAux, eval]; grind
  | a :: p, h, x => by
      have ha : a = 0 := by
        have h0 := h 0
        simp only [eval] at h0
        grind
      have hp_roots : ∀ (k : Nat), eval p ((1 + k : Nat) : Rat) = 0 := by
        intro k
        have hk := h ((1 + k : Nat) : Rat)
        simp only [eval, ha] at hk
        have hnz : ((1 + k : Nat) : Rat) ≠ 0 := by grind
        grind
      have hp_zero : ∀ (y : Rat), eval p y = 0 :=
        eval_zero_of_nat_roots p.length p 1 (Nat.le_refl _) hp_roots
      have hzero_list : ∀ (q : List Rat) (k : Nat),
          (∀ y, eval q y = 0) → ∀ y, eval (antiDerivAux k q) y = 0 := by
        intro q
        induction q with
        | nil => intro _ _ _; simp [antiDerivAux, eval]
        | cons c qs ihq =>
            intro k hq y
            have hc : c = 0 := by
              have h0 := hq 0
              simp only [eval] at h0
              grind
            have hqs_roots : ∀ (j : Nat), eval qs ((1 + j : Nat) : Rat) = 0 := by
              intro j
              have hj := hq ((1 + j : Nat) : Rat)
              simp only [eval, hc] at hj
              have hnz : ((1 + j : Nat) : Rat) ≠ 0 := by grind
              grind
            have hqs_zero : ∀ z, eval qs z = 0 :=
              eval_zero_of_nat_roots qs.length qs 1 (Nat.le_refl _) hqs_roots
            simp only [antiDerivAux, eval, hc, ihq (k + 1) hqs_zero y]
            grind
      simp only [antiDeriv, eval, hzero_list (a :: p) 0 h x]
      grind

private theorem poly_const_of_deriv_zero (p : List Rat)
    (h : ∀ (x : Rat), eval (deriv p) x = 0) (x : Rat) :
    eval p x = eval p 0 := by
  have h1 := coeffs_zero_of_eval_zero (deriv p) h x
  rw [eval_antiDeriv_deriv] at h1
  grind

private theorem eval_deriv_congr (p q : List Rat)
    (h : ∀ (x : Rat), eval p x = eval q x) (x : Rat) :
    eval (deriv p) x = eval (deriv q) x := by
  let d := polyAdd p (polySmul (-1) q)
  have hd : ∀ y, eval d y = 0 := by
    intro y
    simp only [d, eval_polyAdd, eval_polySmul, h y]
    grind
  have hd_deriv : ∀ (r : List Rat), (∀ y, eval r y = 0) → ∀ y, eval (deriv r) y = 0 := by
    intro r
    induction r with
    | nil => intro _ _; simp [deriv, eval]
    | cons c rs ihr =>
        intro hr y
        have hc : c = 0 := by
          have h0 := hr 0
          simp only [eval] at h0
          grind
        have hrs_roots : ∀ (j : Nat), eval rs ((1 + j : Nat) : Rat) = 0 := by
          intro j
          have hj := hr ((1 + j : Nat) : Rat)
          simp only [eval, hc] at hj
          have hnz : ((1 + j : Nat) : Rat) ≠ 0 := by grind
          grind
        have hrs_zero : ∀ z, eval rs z = 0 :=
          eval_zero_of_nat_roots rs.length rs 1 (Nat.le_refl _) hrs_roots
        rw [eval_deriv_cons, hrs_zero y, ihr hrs_zero y]
        grind
  have h0 := hd_deriv d hd x
  simp only [d, eval_deriv_polyAdd, eval_deriv_polySmul] at h0
  grind

private theorem poly_const_of_centralDiff_zero (p : List Rat)
    (h : ∀ (x : Rat), eval (centralDiff p) x = 0) (x : Rat) :
    eval p x = eval p 0 := by
  have hstep : ∀ (y : Rat), eval p (y + 1) = eval p y := by
    intro y
    have hy := h (y + 1 / 2)
    rw [eval_centralDiff] at hy
    have h1 : y + 1 / 2 + 1 / 2 = y + 1 := by grind
    have h2 : y + 1 / 2 - 1 / 2 = y := by grind
    rw [h1, h2] at hy
    grind
  have hnat : ∀ (k : Nat), eval p (k : Rat) = eval p 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        have heq : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
        rw [heq, hstep (k : Rat), ih]
  let q := polyAdd p [-eval p 0]
  have hq : ∀ (k : Nat), eval q ((0 + k : Nat) : Rat) = 0 := by
    intro k
    have heq : ((0 + k : Nat) : Rat) = (k : Rat) := by grind
    simp only [q, eval_polyAdd, eval, heq, hnat k]
    grind
  have hqx := eval_zero_of_nat_roots q.length q 0 (Nat.le_refl _) hq x
  simp only [q, eval_polyAdd, eval] at hqx
  grind

private theorem deriv_bernoulli (n : Nat) (x : Rat) :
    eval (deriv (bernoulliPoly (n + 1))) x =
      ((n + 1 : Nat) : Rat) * eval (bernoulliPoly n) x := by
  simp only [bernoulliPoly, eval_deriv_polyAdd, eval_deriv_polySmul, deriv_antiDeriv]
  simp only [deriv, derivAux, eval]
  grind

private theorem integral_bernoulli (n : Nat) :
    eval (antiDeriv (bernoulliPoly (n + 1))) 1 = 0 := by
  simp only [bernoulliPoly, eval_antiDeriv_polyAdd]
  simp only [antiDeriv, antiDerivAux, eval]
  grind

private theorem diff_bernoulli :
    ∀ (n : Nat) (x : Rat),
      eval (bernoulliPoly (n + 1)) (x + 1) - eval (bernoulliPoly (n + 1)) x =
        ((n + 1 : Nat) : Rat) * x ^ n
  | 0, x => by
      simp only [bernoulliPoly, antiDeriv, antiDerivAux, polySmul, polyAdd, eval]
      grind
  | n + 1, x => by
      let D := polyAdd
        (polyAdd (polyShift 1 (bernoulliPoly (n + 2))) (polySmul (-1) (bernoulliPoly (n + 2))))
        (polySmul (-((n + 2 : Nat) : Rat)) (monomial (n + 1)))
      have hD_deriv : ∀ y, eval (deriv D) y = 0 := by
        intro y
        simp only [D, eval_deriv_polyAdd, eval_deriv_polySmul, eval_deriv_polyShift,
                   deriv_bernoulli, eval_deriv_monomial]
        have ih := diff_bernoulli n y
        grind
      have hD_zero : eval D 0 = 0 := by
        simp only [D, eval_polyAdd, eval_polySmul, eval_polyShift, eval_monomial]
        have h1 : (0 : Rat) + 1 = 1 := by grind
        have h2 : (0 : Rat) ^ (n + 1) = 0 := by grind
        rw [h1, h2]
        have hftc := eval_antiDeriv_deriv (bernoulliPoly (n + 2)) 1
        have hder : ∀ y, eval (deriv (bernoulliPoly (n + 2))) y =
            eval (polySmul ((n + 2 : Nat) : Rat) (bernoulliPoly (n + 1))) y := by
          intro y
          rw [deriv_bernoulli, eval_polySmul]
        have hint : eval (antiDeriv (deriv (bernoulliPoly (n + 2)))) 1 =
            eval (antiDeriv (polySmul ((n + 2 : Nat) : Rat) (bernoulliPoly (n + 1)))) 1 := by
          let R := polyAdd (deriv (bernoulliPoly (n + 2)))
            (polySmul (-1) (polySmul ((n + 2 : Nat) : Rat) (bernoulliPoly (n + 1))))
          have hR : ∀ y, eval R y = 0 := by
            intro y
            simp only [R, eval_polyAdd, eval_polySmul, hder y]
            grind
          have hR1 := coeffs_zero_of_eval_zero R hR 1
          simp only [R, eval_antiDeriv_polyAdd, eval_antiDeriv_polySmul] at hR1
          rw [eval_antiDeriv_polySmul]
          grind
        rw [hint, eval_antiDeriv_polySmul, integral_bernoulli n] at hftc
        grind
      have hDx := poly_const_of_deriv_zero D hD_deriv x
      rw [hD_zero] at hDx
      simp only [D, eval_polyAdd, eval_polySmul, eval_polyShift, eval_monomial] at hDx
      grind

private theorem bernoulli_part (n : Nat) (x : Rat) :
    eval (deriv (bernoulliPoly (n + 1))) x = ((n + 1 : Nat) : Rat) * eval (bernoulliPoly n) x ∧
    eval (bernoulliPoly (n + 1)) (x + 1) - eval (bernoulliPoly (n + 1)) x =
      ((n + 1 : Nat) : Rat) * x ^ n :=
  ⟨deriv_bernoulli n x, diff_bernoulli n x⟩

private theorem eval_centralDiff_centralDiffInvAux :
    ∀ (k : Nat) (P : List Rat) (x : Rat),
      eval (centralDiff (centralDiffInvAux k P)) x = x ^ k * eval P x
  | _, [], _ => by
      simp only [centralDiffInvAux, eval_centralDiff, eval]
      grind
  | k, a :: P, x => by
      simp only [centralDiffInvAux, eval_centralDiff, eval_polyAdd, eval_polySmul, eval_polyShift]
      have ih := eval_centralDiff_centralDiffInvAux (k + 1) P x
      rw [eval_centralDiff] at ih
      have h1 : x + 1 / 2 + 1 / 2 = x + 1 := by grind
      have h2 : x - 1 / 2 + 1 / 2 = x := by grind
      rw [h1, h2]
      have hdb := diff_bernoulli k x
      have hmul : a / ((k + 1 : Nat) : Rat) * (((k + 1 : Nat) : Rat) * x ^ k) = a * x ^ k := by
        grind
      simp only [eval]
      grind

private theorem centralDiff_centralDiffInv (P : List Rat) :
    polyEq (centralDiff (centralDiffInv P)) P := by
  intro x
  unfold centralDiffInv
  rw [eval_centralDiff_centralDiffInvAux 0 P x]
  grind

private theorem eval_antiDeriv_antiDeriv_deriv_deriv (Q : List Rat) (x : Rat) :
    eval (antiDeriv (antiDeriv (deriv (deriv Q)))) x =
      eval Q x - eval Q 0 - x * eval (deriv Q) 0 := by
  have hder : ∀ y, eval (antiDeriv (deriv (deriv Q))) y =
      eval (deriv Q) y - eval (deriv Q) 0 := eval_antiDeriv_deriv (deriv Q)
  let S := polyAdd (antiDeriv (deriv (deriv Q)))
    (polySmul (-1) (polyAdd (deriv Q) [-eval (deriv Q) 0]))
  have hS : ∀ y, eval S y = 0 := by
    intro y
    simp only [S, eval_polyAdd, eval_polySmul, hder y, eval]
    grind
  have hS1 := coeffs_zero_of_eval_zero S hS x
  simp only [S, eval_antiDeriv_polyAdd, eval_antiDeriv_polySmul, eval_antiDeriv_deriv] at hS1
  have hconst : eval (antiDeriv [-eval (deriv Q) 0]) x = -x * eval (deriv Q) 0 := by
    simp only [antiDeriv, antiDerivAux, eval]
    grind
  rw [hconst] at hS1
  grind

private theorem phi_psi (P : List Rat) :
    polyEq (phi (psi P).1 (psi P).2) P := by
  intro x
  unfold phi psi
  rw [eval_polyAdd, eval_centralDiff]
  simp only [eval]
  rw [eval_antiDeriv_antiDeriv_deriv_deriv, eval_antiDeriv_antiDeriv_deriv_deriv]
  have hcd := centralDiff_centralDiffInv P x
  rw [eval_centralDiff] at hcd
  grind

private theorem psi_congr (P Q : List Rat) (h : polyEq P Q) :
    extEq (psi P) (psi Q) := by
  let H := polyAdd (centralDiffInv P) (polySmul (-1) (centralDiffInv Q))
  have hH_cd : ∀ y, eval (centralDiff H) y = 0 := by
    intro y
    simp only [H, eval_centralDiff, eval_polyAdd, eval_polySmul]
    have hP := centralDiff_centralDiffInv P y
    have hQ := centralDiff_centralDiffInv Q y
    rw [eval_centralDiff] at hP hQ
    have hPQ := h y
    grind
  have hH_const : ∀ y, eval H y = eval H 0 := poly_const_of_centralDiff_zero H hH_cd
  have hH_d1 : ∀ y, eval (deriv H) y = 0 := by
    intro y
    have hc := eval_deriv_congr H [eval H 0] (by intro z; simp only [eval, hH_const z]; grind) y
    simp only [deriv, derivAux, eval] at hc
    exact hc
  have hH_d2 : ∀ y, eval (deriv (deriv H)) y = 0 := by
    intro y
    have hc := eval_deriv_congr (deriv H) [] (by intro z; simp [eval, hH_d1 z]) y
    simp only [deriv, eval] at hc
    exact hc
  constructor
  · have h0 := hH_d1 0
    simp only [H, eval_deriv_polyAdd, eval_deriv_polySmul] at h0
    unfold psi
    grind
  · intro x
    have hx := hH_d2 x
    have h1 : ∀ y, eval (deriv H) y =
        eval (polyAdd (deriv (centralDiffInv P)) (polySmul (-1) (deriv (centralDiffInv Q)))) y := by
      intro y
      simp only [H, eval_deriv_polyAdd, eval_deriv_polySmul, eval_polyAdd, eval_polySmul]
    have h2 := eval_deriv_congr (deriv H)
      (polyAdd (deriv (centralDiffInv P)) (polySmul (-1) (deriv (centralDiffInv Q)))) h1 x
    rw [hx, eval_deriv_polyAdd, eval_deriv_polySmul] at h2
    unfold psi
    grind

private theorem psi_phi (c : Rat) (f : List Rat) :
    extEq (psi (phi c f)) (c, f) := by
  let R := polyAdd [0, c] (antiDeriv (antiDeriv f))
  have hR_cd : ∀ y, eval (centralDiff R) y = eval (phi c f) y := by
    intro y
    unfold phi
    simp only [R, eval_centralDiff, eval_polyAdd, eval]
    grind
  let H := polyAdd (centralDiffInv (phi c f)) (polySmul (-1) R)
  have hH_cd : ∀ y, eval (centralDiff H) y = 0 := by
    intro y
    simp only [H, eval_centralDiff, eval_polyAdd, eval_polySmul]
    have h1 := centralDiff_centralDiffInv (phi c f) y
    have h2 := hR_cd y
    rw [eval_centralDiff] at h1 h2
    grind
  have hH_const : ∀ y, eval H y = eval H 0 := poly_const_of_centralDiff_zero H hH_cd
  have hH_d1 : ∀ y, eval (deriv H) y = 0 := by
    intro y
    have hc := eval_deriv_congr H [eval H 0] (by intro z; simp only [eval, hH_const z]; grind) y
    simp only [deriv, derivAux, eval] at hc
    exact hc
  have hH_d2 : ∀ y, eval (deriv (deriv H)) y = 0 := by
    intro y
    have hc := eval_deriv_congr (deriv H) [] (by intro z; simp [eval, hH_d1 z]) y
    simp only [deriv, eval] at hc
    exact hc
  have hR_d1 : ∀ y, eval (deriv R) y = c + eval (antiDeriv f) y := by
    intro y
    dsimp only [R]
    rw [eval_deriv_polyAdd, deriv_antiDeriv]
    simp only [deriv, derivAux, eval]
    grind
  have hR_d2 : ∀ y, eval (deriv (deriv R)) y = eval f y := by
    intro y
    have h1 := eval_deriv_congr (deriv R) (polyAdd [c] (antiDeriv f))
      (by intro z; simp only [hR_d1 z, eval_polyAdd, eval]; grind) y
    rw [h1, eval_deriv_polyAdd, deriv_antiDeriv]
    simp only [deriv, derivAux, eval]
    grind
  constructor
  · have h0 := hH_d1 0
    simp only [H, eval_deriv_polyAdd, eval_deriv_polySmul] at h0
    have hR0 := hR_d1 0
    have ha0 : eval (antiDeriv f) 0 = 0 := by simp only [antiDeriv, eval]; grind
    rw [ha0] at hR0
    unfold psi
    grind
  · intro x
    have hx := hH_d2 x
    have h1 : ∀ y, eval (deriv H) y =
        eval (polyAdd (deriv (centralDiffInv (phi c f))) (polySmul (-1) (deriv R))) y := by
      intro y
      simp only [H, eval_deriv_polyAdd, eval_deriv_polySmul, eval_polyAdd, eval_polySmul]
    have h2 := eval_deriv_congr (deriv H)
      (polyAdd (deriv (centralDiffInv (phi c f))) (polySmul (-1) (deriv R))) h1 x
    rw [hx, eval_deriv_polyAdd, eval_deriv_polySmul, hR_d2 x] at h2
    unfold psi
    grind

private theorem phi_monomial (n : Nat) (t : Rat) :
    eval (phi 0 (monomial n)) t =
      ((t + 1 / 2) ^ (n + 2) - (t - 1 / 2) ^ (n + 2)) /
        (((n + 1 : Nat) : Rat) * ((n + 2 : Nat) : Rat)) := by
  have h2 : ∀ y, eval (antiDeriv (antiDeriv (monomial n))) y =
      y ^ (n + 2) / (((n + 1 : Nat) : Rat) * ((n + 2 : Nat) : Rat)) := by
    intro y
    let S := polyAdd (antiDeriv (monomial n))
      (polySmul (-1 / ((n + 1 : Nat) : Rat)) (monomial (n + 1)))
    have hS : ∀ z, eval S z = 0 := by
      intro z
      simp only [S, eval_polyAdd, eval_polySmul, eval_antiDeriv_monomial, eval_monomial]
      grind
    have hS1 := coeffs_zero_of_eval_zero S hS y
    simp only [S, eval_antiDeriv_polyAdd, eval_antiDeriv_polySmul, eval_antiDeriv_monomial] at hS1
    grind
  unfold phi
  rw [eval_polyAdd, eval_centralDiff, h2, h2]
  simp only [eval]
  grind

private theorem centralDiffInvAux_monomial :
    ∀ (n k : Nat) (x : Rat),
      eval (centralDiffInvAux k (monomial n)) x =
        eval (polyShift (1 / 2) (bernoulliPoly (k + n + 1))) x / ((k + n + 1 : Nat) : Rat)
  | 0, k, x => by
      simp only [monomial, centralDiffInvAux, eval_polyAdd, eval_polySmul, eval]
      have h : k + 0 + 1 = k + 1 := by omega
      rw [h]
      grind
  | n + 1, k, x => by
      simp only [monomial, centralDiffInvAux, eval_polyAdd, eval_polySmul,
                 centralDiffInvAux_monomial n (k + 1) x]
      have h0 : (0 : Rat) / ((k + 1 : Nat) : Rat) = 0 := by grind
      have h1 : k + 1 + n + 1 = k + (n + 1) + 1 := by omega
      rw [h0, h1]
      grind

private theorem psi_monomial_fst (n : Nat) :
    (psi (monomial n)).1 = eval (bernoulliPoly n) (1 / 2) := by
  have hcdi : ∀ y, eval (centralDiffInv (monomial n)) y =
      eval (polySmul (1 / ((n + 1 : Nat) : Rat)) (polyShift (1 / 2) (bernoulliPoly (n + 1)))) y := by
    intro y
    unfold centralDiffInv
    rw [centralDiffInvAux_monomial n 0 y, eval_polySmul]
    have h : 0 + n + 1 = n + 1 := by omega
    rw [h]
    grind
  have hd := eval_deriv_congr _ _ hcdi 0
  rw [eval_deriv_polySmul, eval_deriv_polyShift, deriv_bernoulli] at hd
  unfold psi
  rw [hd]
  have h0 : (0 : Rat) + 1 / 2 = 1 / 2 := by grind
  rw [h0]
  grind

private theorem psi_monomial_snd (n : Nat) (x : Rat) :
    eval (psi (monomial (n + 1))).2 x =
      ((n + 1 : Nat) : Rat) * eval (bernoulliPoly n) (x + 1 / 2) := by
  have hcdi : ∀ y, eval (centralDiffInv (monomial (n + 1))) y =
      eval (polySmul (1 / ((n + 2 : Nat) : Rat)) (polyShift (1 / 2) (bernoulliPoly (n + 2)))) y := by
    intro y
    unfold centralDiffInv
    rw [centralDiffInvAux_monomial (n + 1) 0 y, eval_polySmul]
    have h : 0 + (n + 1) + 1 = n + 2 := by omega
    rw [h]
    grind
  have hd1 : ∀ y, eval (deriv (centralDiffInv (monomial (n + 1)))) y =
      eval (polyShift (1 / 2) (bernoulliPoly (n + 1))) y := by
    intro y
    rw [eval_deriv_congr _ _ hcdi y, eval_deriv_polySmul, eval_deriv_polyShift, deriv_bernoulli,
        eval_polyShift]
    grind
  have hd2 := eval_deriv_congr _ _ hd1 x
  rw [eval_deriv_polyShift, deriv_bernoulli] at hd2
  unfold psi
  exact hd2

private theorem algebra_part :
    (∀ (u v : Rat × List Rat), extEq (umbralMul u v) (umbralMul v u)) ∧
    (∀ (u v w : Rat × List Rat),
      extEq (umbralMul (umbralMul u v) w) (umbralMul u (umbralMul v w))) ∧
    (∀ (u : Rat × List Rat), extEq (umbralMul (1, []) u) u) ∧
    (∀ (u v : Rat × List Rat),
      polyEq (phi (umbralMul u v).1 (umbralMul u v).2)
        (polyMul (phi u.1 u.2) (phi v.1 v.2))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v
    apply psi_congr
    intro x
    rw [eval_polyMul, eval_polyMul]
    grind
  · intro u v w
    apply psi_congr
    intro x
    rw [eval_polyMul, eval_polyMul]
    have h1 := phi_psi (polyMul (phi u.1 u.2) (phi v.1 v.2)) x
    have h2 := phi_psi (polyMul (phi v.1 v.2) (phi w.1 w.2)) x
    unfold umbralMul
    rw [h1, h2, eval_polyMul, eval_polyMul]
    grind
  · intro u
    have h1 : extEq (umbralMul (1, []) u) (psi (phi u.1 u.2)) := by
      apply psi_congr
      intro x
      rw [eval_polyMul]
      have hunit : eval (phi 1 []) x = 1 := by
        simp only [phi, centralDiff, antiDeriv, antiDerivAux, eval_polyAdd, eval_polySmul, eval_polyShift, eval]
        grind
      rw [hunit]
      grind
    have h2 := psi_phi u.1 u.2
    exact ⟨h1.1.trans h2.1, fun x => (h1.2 x).trans (h2.2 x)⟩
  · intro u v
    exact phi_psi (polyMul (phi u.1 u.2) (phi v.1 v.2))

private theorem extEq_umbralMul_of_phi (u v target : Rat × List Rat)
    (h : polyEq (polyMul (phi u.1 u.2) (phi v.1 v.2)) (phi target.1 target.2)) :
    extEq (umbralMul u v) target := by
  have h1 := psi_congr _ _ h
  have h2 := psi_phi target.1 target.2
  exact ⟨h1.1.trans h2.1, fun x => (h1.2 x).trans (h2.2 x)⟩

private theorem benchmarks_part :
    extEq (umbralMul (0, [0, 1]) (0, [0, 1]))
      (1 / 180, [0, -1 / 6, 0, 1]) ∧
    extEq (umbralMul (0, [-4, 1, -3, 2]) (0, [1, -3, 2]))
      (127 / 420, [-113 / 120, -63 / 10, 1007 / 60, -41 / 3, 10, -17 / 2, 7 / 3]) := by
  constructor
  · apply extEq_umbralMul_of_phi
    intro x
    simp only [phi, centralDiff, antiDeriv, antiDerivAux, eval_polyMul, eval_polyAdd,
               eval_polySmul, eval_polyShift, eval]
    grind
  · apply extEq_umbralMul_of_phi
    intro x
    simp only [phi, centralDiff, antiDeriv, antiDerivAux, eval_polyMul, eval_polyAdd,
               eval_polySmul, eval_polyShift, eval]
    grind

end OMA.P_mo_403704

theorem OMA.solution : type_of% @OMA.S_mo_403704.main :=
  ⟨OMA.P_mo_403704.bernoulli_part,
   ⟨OMA.P_mo_403704.phi_monomial,
    OMA.P_mo_403704.psi_monomial_fst,
    OMA.P_mo_403704.psi_monomial_snd⟩,
   ⟨OMA.P_mo_403704.centralDiff_centralDiffInv,
    OMA.P_mo_403704.phi_psi,
    OMA.P_mo_403704.psi_phi⟩,
   OMA.P_mo_403704.algebra_part,
   OMA.P_mo_403704.benchmarks_part⟩
