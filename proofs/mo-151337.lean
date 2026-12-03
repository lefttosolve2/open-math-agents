import OMAStatements.S_mo_151337

open scoped BigOperators
open OMA.S_mo_151337

namespace OMA.BatchTree

private def potential (s : List ℕ) : ℝ := (s.map fun d => (2 : ℝ)^d).sum

private theorem listMono {s : List ℕ} {f g : ℕ → ℝ} (h : ∀ d ∈ s, f d ≤ g d) :
    (s.map f).sum ≤ (s.map g).sum := by
  induction s with
  | nil => simp
  | cons d s ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h d (by simp)) (ih fun e he => h e (by simp [he]))

private theorem listScale (s : List ℕ) (K : ℝ) (f : ℕ → ℝ) :
    (s.map fun d => K * f d).sum = K * (s.map f).sum := by
  induction s with
  | nil => simp
  | cons d s ih => simp [ih, mul_add]

private theorem averageMono {M : ℕ} {q : ℕ → ℝ} {f g : List ℕ → ℝ} {s : List ℕ}
    (hq : ∀ m ∈ Finset.range (M+1), 0 ≤ q m)
    (h : ∀ d ∈ s, ∀ m ∈ Finset.range (M+1), f (grow s d m) ≤ g (grow s d m)) :
    average M q f s ≤ average M q g s := by
  unfold average
  exact div_le_div_of_nonneg_right (listMono fun d hd =>
    Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (h d hd m hm) (hq m hm)) (by positivity)

private theorem averageScale (M : ℕ) (q : ℕ → ℝ) (s : List ℕ) (K : ℝ) :
    average M q (fun z => K * potential z) s = K * average M q potential s := by
  unfold average
  have heq : ∀ d : ℕ, ∑ m ∈ Finset.range (M+1), q m * (K * potential (grow s d m)) =
      K * ∑ m ∈ Finset.range (M+1), q m * potential (grow s d m) := by
    intro d
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    ring
  simp only [heq, listScale, mul_div_assoc]

private theorem potential_nonneg (s : List ℕ) : 0 ≤ potential s := by
  unfold potential
  induction s with
  | nil => simp
  | cons d s ih => simp only [List.map_cons, List.sum_cons]; positivity

private theorem potentialGrow (s : List ℕ) (d m : ℕ) :
    potential (grow s d m) = potential s + (1+2*(m : ℝ)) * 2^d := by
  simp [grow, potential, List.sum_replicate, pow_succ, nsmul_eq_mul]
  ring

private theorem averagePotential {M : ℕ} {q : ℕ → ℝ} {s : List ℕ}
    (hq : ∀ m ∈ Finset.range (M+1), 0 ≤ q m)
    (hsum : ∑ m ∈ Finset.range (M+1), q m = 1) {t : ℕ} (ht : 0 < t)
    (hts : t ≤ s.length) :
    average M q potential s ≤ (1+(1+2*(M : ℝ))/(t : ℝ)) * potential s := by
  let c : ℝ := 1+2*(M:ℝ)
  have H : ∀ d : ℕ, ∑ m ∈ Finset.range (M+1), q m * potential (grow s d m) ≤
      potential s + c * 2^d := by
    intro d
    calc
      _ ≤ ∑ m ∈ Finset.range (M+1), q m * (potential s + c * 2^d) := by
        apply Finset.sum_le_sum
        intro m hm
        apply mul_le_mul_of_nonneg_left _ (hq m hm)
        rw [potentialGrow]
        have hm' : (m : ℝ) ≤ M := by exact_mod_cast (show m ≤ M by simpa using hm)
        gcongr <;> dsimp [c] <;> linarith
      _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]
  have hlen : (0 : ℝ) < s.length := by exact_mod_cast lt_of_lt_of_le ht hts
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hle : (t : ℝ) ≤ s.length := by exact_mod_cast hts
  have hS := potential_nonneg s
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have constSum (l : List ℕ) (v : ℝ) : (l.map fun _ => v).sum = (l.length : ℝ) * v := by
    induction l with
    | nil => simp
    | cons d l ih => simp [ih]; ring
  have hconst := constSum s (potential s)
  unfold average
  calc
    _ ≤ (s.map fun d => potential s + c * 2^d).sum / s.length :=
      div_le_div_of_nonneg_right (listMono fun d _ => H d) hlen.le
    _ = potential s + (c / (s.length : ℝ)) * potential s := by
      rw [List.sum_map_add, listScale, hconst]
      change ((s.length : ℝ) * potential s + c * potential s) / s.length = _
      field_simp
    _ ≤ (1+c/(t : ℝ)) * potential s := by
      rw [add_mul, one_mul]
      exact add_le_add_right
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hc ht' hle) hS) _

private theorem exceedsPotential (h : ℕ) (s : List ℕ) :
    exceeds h s ≤ potential s / (2 : ℝ)^h := by
  unfold exceeds
  split_ifs with hx
  · rcases hx with ⟨d, hd, hhd⟩
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2^h)).2
    rw [one_mul]
    have hd' : (2 : ℝ)^d ∈ s.map (fun j => (2 : ℝ)^j) := List.mem_map.mpr ⟨d, hd, rfl⟩
    have hs : (2 : ℝ)^d ≤ potential s := by
      apply List.single_le_sum ?_ _ hd'
      intro x hx
      rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
      positivity
    exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hhd).trans hs
  · exact div_nonneg (potential_nonneg s) (by positivity)

private theorem bernoulli (c t : ℕ) (ht : 0 < t) :
    1+(c : ℝ)/(t : ℝ) ≤ (((t : ℝ)+1)/(t : ℝ))^c := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hb := one_add_mul_le_pow (a := (t : ℝ)⁻¹)
    (show (-2 : ℝ) ≤ (t : ℝ)⁻¹ from le_trans (by norm_num) (inv_nonneg.mpr ht'.le)) c
  rw [show (((t : ℝ)+1)/(t : ℝ)) = 1+(t : ℝ)⁻¹ by field_simp]
  simpa [div_eq_mul_inv] using hb

private theorem recursiveBound {M : ℕ} {q : ℕ → ℝ}
    (hq : ∀ m ∈ Finset.range (M+1), 0 ≤ q m)
    (hsum : ∑ m ∈ Finset.range (M+1), q m = 1)
    (h n t : ℕ) (s : List ℕ) (ht : 0 < t) (hts : t ≤ s.length) :
    expectation M q (exceeds h) n s ≤
      ((((t : ℝ)+n)/(t : ℝ))^(1+2*M) / (2 : ℝ)^h) * potential s := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  induction n generalizing t s with
  | zero =>
    simpa [expectation, ht'.ne', div_eq_mul_inv, mul_comm] using exceedsPotential h s
  | succ n ih =>
    let c : ℕ := 1+2*M
    let K : ℝ := ((((t : ℝ)+1+n)/((t : ℝ)+1))^c / (2 : ℝ)^h)
    have hK : 0 ≤ K := by dsimp [K]; positivity
    rw [expectation]
    calc
      _ ≤ average M q (fun z => K * potential z) s := by
        apply averageMono hq
        intro d hd m hm
        have hlen : t+1 ≤ (grow s d m).length := by simp [grow]; omega
        simpa [K, c] using ih (t+1) (grow s d m) (by omega) hlen (by positivity)
      _ = K * average M q potential s := averageScale M q s K
      _ ≤ K * ((1+(1+2*(M : ℝ))/(t : ℝ)) * potential s) :=
        mul_le_mul_of_nonneg_left (averagePotential hq hsum ht hts) hK
      _ ≤ K * (((((t : ℝ)+1)/(t : ℝ))^c) * potential s) := by
        have hb := bernoulli c t ht
        push_cast [c] at hb
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hb (potential_nonneg s)) hK
      _ = _ := by
        dsimp [K, c]
        push_cast
        rw [show (t : ℝ) + ((n : ℝ)+1) = (t : ℝ)+1+n by ring]
        rw [div_mul_eq_mul_div, ← mul_assoc, div_mul_eq_mul_div, ← mul_pow]
        congr 3
        field_simp

end OMA.BatchTree

open OMA.BatchTree

theorem OMA.solution : type_of% @OMA.S_mo_151337.main := by
  intro M q hq hsum
  have H : ∀ n h : ℕ, expectation M q (exceeds h) n [0] ≤
      ((n + 1 : ℕ) : ℝ) ^ (1 + 2 * M) / 2 ^ h := by
    intro n h
    simpa [potential, add_comm] using recursiveBound hq hsum h n 1 [0] (by decide) (by decide)
  refine ⟨H, fun n => (H n _).trans ?_⟩
  let x : ℝ := ((n+1 : ℕ) : ℝ)
  let c := 1+2*M
  let L := Nat.log 2 (n+1)+1
  change x^c / (2 : ℝ)^( (c+2)*L) ≤ 1/x^2
  have hx : 0 < x := by dsimp [x]; positivity
  have hL : x ≤ (2 : ℝ)^L := by
    dsimp [x, L]
    exact_mod_cast (Nat.lt_pow_succ_log_self (show 1 < (2 : ℕ) by decide) (n+1)).le
  rw [Nat.mul_comm (c+2) L, pow_mul]
  calc
    _ ≤ x^c / x^(c+2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_left₀ hx.le hL _
    _ = _ := by
      rw [pow_add x c 2]
      apply (div_eq_div_iff (by positivity) (by positivity)).2
      ring
