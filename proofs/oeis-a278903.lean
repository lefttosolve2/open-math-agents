import OMAStatements.S_oeis_a278903
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Vandermonde

/-!
Dobiński's identity realizes the entries as positive sums of the kernels
k^((i+j+1)^2). For positive k the g is k times diagonal factors times
exp(2 log(k) i j). Expanding the exponential gives a sum of squares.
The k = 2 summand is strictly positive by Vandermonde injectivity.
-/

namespace OMA.S_oeis_a278903

open Finset Matrix

private theorem c {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (P : ∀ i ∈ s, Summable (f i)) : Summable (fun k => ∑ i ∈ s, f i k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact summable_zero
  | insert a s ha ih =>
    have U : Summable (f a) := P a (mem_insert_self _ _)
    have F : Summable (fun k => ∑ i ∈ s, f i k) := ih (fun i G => P i (mem_insert_of_mem G))
    simpa only [sum_insert ha] using U.add F

private theorem m {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (P : ∀ i ∈ s, Summable (f i)) :
    (∑' k, ∑ i ∈ s, f i k) = ∑ i ∈ s, ∑' k, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have U : Summable (f a) := P a (mem_insert_self _ _)
    have hsf (i : ι) (G : i ∈ s) := P i (mem_insert_of_mem G)
    have F := c s f hsf
    simp only [sum_insert ha]
    rw [U.tsum_add F, ih hsf]

private theorem C (x : ℝ) : Real.exp x = ∑' k : ℕ, x^k / (k.factorial : ℝ) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private noncomputable def b (n k : ℕ) : ℝ := (k : ℝ)^n / (k.factorial : ℝ)

private theorem y (n k : ℕ) :
    b (n+1) (k+1) =
      ∑ i ∈ range (n+1), (n.choose i : ℝ)*b (n-i) k := by
  have h : (k : ℝ)+1 ≠ 0 := by positivity
  have P : (k.factorial : ℝ) ≠ 0 := by positivity
  have Z : ((k : ℝ)+1)^n =
      ∑ i ∈ range (n+1), (n.choose i : ℝ)*(k : ℝ)^(n-i) := by
    rw [add_comm, add_pow]
    simp [mul_comm]
  unfold b
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ,
    show ((k : ℝ)+1)^n*((k : ℝ)+1)/(((k : ℝ)+1)*(k.factorial : ℝ)) =
      ((k : ℝ)+1)^n/(k.factorial : ℝ) by field_simp <;> ring,
    Z, sum_div]
  apply sum_congr rfl
  intro i _
  ring

private theorem e (n : ℕ) : Summable (b n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have h : b 0 = fun k => (1 : ℝ)/(k.factorial : ℝ) := by
        funext k
        simp only [b,pow_zero]
      rw [h]
      simpa only [one_pow] using Real.summable_pow_div_factorial 1
    | succ n =>
      apply (summable_nat_add_iff 1).mp
      simp only [y]
      apply c (range (n+1)) (fun i k => (n.choose i : ℝ)*b (n-i) k)
      intro i G
      exact (ih (n-i) (by omega)).mul_left _

private theorem Q (n : ℕ) :
    Real.exp 1*(Nat.bell n : ℝ) = ∑' k, b n k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [C, b]
    | succ n =>
      rw [(e (n+1)).tsum_eq_zero_add]
      simp only [b, Nat.cast_zero, zero_pow (Nat.succ_ne_zero _), zero_div, zero_add]
      change Real.exp 1*(Nat.bell (n+1) : ℝ) = ∑' k, b (n+1) (k+1)
      simp only [y]
      rw [m (range (n+1)) (fun i k => (n.choose i : ℝ)*b (n-i) k)
        (fun i _ => (e (n-i)).mul_left _)]
      simp_rw [Summable.tsum_mul_left _ (e _), ← ih _ (Nat.lt_succ_of_le (Nat.sub_le _ _))]
      have h : Iic n = range (n+1) := by
        ext i
        simp only [mem_Iic, mem_range]
        omega
      rw [Nat.bell_succ, h, Nat.cast_sum, mul_sum]
      apply sum_congr rfl
      intro i _
      push_cast
      ring


private noncomputable def o {n : ℕ} (v : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, v i * v j * Real.exp (t * (i.val : ℝ) * (j.val : ℝ))

private noncomputable def l {n : ℕ} (v : Fin n → ℝ) (t : ℝ) (d : ℕ) : ℝ :=
  (t^d / (d.factorial : ℝ)) * (∑ i, v i * (i.val : ℝ)^d)^2

private theorem q {n : ℕ} (v : Fin n → ℝ) (t : ℝ) (d : ℕ) :
    l v t d =
      ∑ i, ∑ j, v i * v j * ((t * (i.val : ℝ) * (j.val : ℝ))^d / (d.factorial : ℝ)) := by
  unfold l
  rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_pow, mul_pow]
  ring

private theorem z {n : ℕ} (v : Fin n → ℝ) (t : ℝ) :
    Summable (l v t) ∧ (∑' d, l v t d) = o v t := by
  let f (i j : Fin n) (d : ℕ) :=
    v i*v j*((t*(i.val : ℝ)*(j.val : ℝ))^d/(d.factorial : ℝ))
  have F (i j : Fin n) : Summable (f i j) :=
    (Real.summable_pow_div_factorial _).mul_left _
  have G (i : Fin n) : Summable (fun d => ∑ j, f i j d) :=
    c univ (f i) (fun j _ => F i j)
  constructor
  · have P : l v t = fun d => ∑ i, ∑ j, f i j d := by
      funext d
      exact q v t d
    rw [P]
    exact c univ (fun i d => ∑ j, f i j d) (fun i _ => G i)
  · simp_rw [q]
    rw [m univ (fun i d => ∑ j, f i j d) (fun i _ => G i)]
    unfold o
    apply sum_congr rfl
    intro i _
    rw [m univ (f i) (fun j _ => F i j)]
    apply sum_congr rfl
    intro j _
    dsimp [f]
    rw [Summable.tsum_mul_left _ (Real.summable_pow_div_factorial _), ← C]

private theorem u {n : ℕ} (v : Fin n → ℝ) (t : ℝ) (N : 0 ≤ t) (d : ℕ) :
    0 ≤ l v t d := by
  unfold l
  exact mul_nonneg (div_nonneg (pow_nonneg N _) (by positivity)) (sq_nonneg _)

private theorem A {n : ℕ} (v : Fin n → ℝ) (t : ℝ) (N : 0 ≤ t) :
    0 ≤ o v t := by
  rw [← (z v t).2]
  exact tsum_nonneg (u v t N)

private theorem J {n : ℕ} (v : Fin n → ℝ) (t : ℝ) (N : 0 < t) (hv : v ≠ 0) :
    0 < o v t := by
  classical
  have h : ∃ d : Fin n, (∑ i : Fin n, v i * (i.val : ℝ)^d.val) ≠ 0 := by
    by_contra! hn
    apply hv
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (f := fun i : Fin n => (i.val : ℝ))
    · intro i j hcast
      change (i.val : ℝ) = (j.val : ℝ) at hcast
      exact Fin.ext (by exact_mod_cast hcast)
    · exact hn
  obtain ⟨d,hd⟩ := h
  have R : 0 < l v t d.val := by
    unfold l
    exact mul_pos (div_pos (pow_pos N _) (by positivity)) (sq_pos_of_ne_zero hd)
  obtain ⟨hs,he⟩ := z v t
  rw [←he]
  exact R.trans_le (F.le_tsum d.val (fun j _ => u v t N.le j))

private noncomputable def g {n : ℕ} (v : Fin n → ℝ) (r : ℕ) : ℝ :=
  ∑ i, ∑ j, v i * v j * (r : ℝ)^((i.val+j.val+1)^2)

private noncomputable def O {n : ℕ} (v : Fin n → ℝ) (r : ℕ) (i : Fin n) : ℝ :=
  v i*(r:ℝ)^(i.val^2+2*i.val)

private theorem w {n : ℕ} (v : Fin n → ℝ) (r : ℕ) (Y : 0 < r) :
    g v r = (r:ℝ) * o (O v r) (2*Real.log (r:ℝ)) := by
  unfold g o
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  have X : 2 * Real.log (r:ℝ) * (i.val:ℝ) * (j.val:ℝ) =
      ((2*i.val*j.val : ℕ) : ℝ)*Real.log (r:ℝ) := by
    push_cast
    ring
  rw [X, Real.exp_nat_mul, Real.exp_log (by exact_mod_cast Y),
    show (i.val+j.val+1)^2=1+(i.val^2+2*i.val)+(j.val^2+2*j.val)+2*i.val*j.val by ring]
  simp only [pow_add, pow_one, O]
  ring

private theorem L {n : ℕ} (v : Fin n → ℝ) : g v 0 = 0 := by
  unfold g
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  have S : (i.val+j.val+1)^2 ≠ 0 := by positivity
  simp [zero_pow S]

private theorem H {n : ℕ} (v : Fin n → ℝ) (r : ℕ) : 0 ≤ g v r := by
  by_cases h : r=0
  · subst r
    rw [L]
  · rw [w v r (by omega)]
    have Y : (1:ℝ) ≤ r := by exact_mod_cast (show 1≤r by omega)
    exact mul_nonneg (by positivity)
      (A _ _ (mul_nonneg (by positivity) (Real.log_nonneg Y)))

private theorem E {n : ℕ} (v : Fin n → ℝ) (hv : v ≠ 0) : 0 < g v 2 := by
  rw [w v 2 (by decide)]
  have N : 0 < 2*Real.log ((2:ℕ):ℝ) :=
    mul_pos (by positivity) (Real.log_pos (by norm_num))
  refine mul_pos (by positivity) (J _ _ N ?_)
  intro h
  apply hv
  funext i
  have G := congrFun h i
  change v i * ((2:ℕ):ℝ)^(i.val^2+2*i.val) = 0 at G
  exact (mul_eq_zero.mp G).resolve_right (by positivity)


private noncomputable def p {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, v i*v j*(Nat.bell ((i.val+j.val+1)^2) : ℝ)

private theorem D {n : ℕ} (v : Fin n → ℝ) (r : ℕ) :
    g v r/(r.factorial : ℝ) =
      ∑ i, ∑ j, v i*v j*b ((i.val+j.val+1)^2) r := by
  unfold g b
  rw [sum_div]
  apply sum_congr rfl
  intro i _
  rw [sum_div]
  apply sum_congr rfl
  intro j _
  ring

private theorem B {n : ℕ} (v : Fin n → ℝ) :
    Summable (fun r => g v r/(r.factorial : ℝ)) ∧
      (∑' r, g v r/(r.factorial : ℝ)) = Real.exp 1*p v := by
  let f (i j : Fin n) (r : ℕ) := v i*v j*b ((i.val+j.val+1)^2) r
  have F (i j : Fin n) : Summable (f i j) := (e _).mul_left _
  have G (i : Fin n) : Summable (fun r => ∑ j, f i j r) :=
    c univ (f i) (fun j _ => F i j)
  constructor
  · simp_rw [D]
    exact c univ (fun i r => ∑ j, f i j r) (fun i _ => G i)
  · simp_rw [D]
    rw [m univ (fun i r => ∑ j, f i j r) (fun i _ => G i)]
    unfold p
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [m univ (f i) (fun j _ => F i j), mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp [f]
    rw [Summable.tsum_mul_left _ (e _), ← Q]
    ring

private theorem I {n : ℕ} (v : Fin n → ℝ) (hv : v ≠ 0) : 0 < p v := by
  obtain ⟨hs,ht⟩ := B v
  have R : 0 < g v 2/(Nat.factorial 2 : ℝ) := div_pos (E v hv) (by positivity)
  have W := F.le_tsum 2 (fun r _ => div_nonneg (H v r) (by positivity))
  rw [N] at W
  exact (mul_pos_iff_of_pos_left (Real.exp_pos 1)).1 (R.trans_le W)

private theorem K (n : ℕ) : 0 < (hankel n).det := by
  let M := (Int.castRingHom ℝ).mapMatrix (hankel n)
  have S (i j : Fin n) : M i j = (Nat.bell ((i.val+j.val+1)^2) : ℝ) := by
    simp [M, hankel]
  have hp : M.PosDef := by
    try rw [Matrix.posDef_iff_dotProduct_mulVec]
    constructor
    · apply Matrix.IsHermitian.ext
      intro i j
      rw [S,S,add_comm j.val i.val]
      simp
    · intro v hv
      have V : dotProduct (star v) (M *ᵥ v) = p v := by
        unfold dotProduct Matrix.mulVec p
        apply sum_congr rfl
        intro i _
        change star v i * (∑ j, M i j*v j) = _
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        rw [S]
        simp only [Pi.star_apply, star_trivial]
        ring
      rw [V]
      exact I v hv
  have h := hp.det_pos
  have T := (Int.castRingHom ℝ).map_det (hankel n)
  change ((hankel n).det : ℝ) = M.det at T
  rw [← T] at h
  exact_mod_cast h

end OMA.S_oeis_a278903

theorem OMA.solution : type_of% @OMA.S_oeis_a278903.main :=
  OMA.S_oeis_a278903.bell_det_pos
