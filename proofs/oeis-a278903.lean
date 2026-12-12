import OMAStatements.S_oeis_a278903
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Vandermonde


namespace OMA.S_oeis_a278903

open Finset Matrix

private theorem q1 {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Summable (f i)) : Summable (fun k => ∑ i ∈ s, f i k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact summable_zero
  | insert a s ha ih =>
    have hsa : Summable (f a) := hf a (mem_insert_self _ _)
    have hs : Summable (fun k => ∑ i ∈ s, f i k) := ih (fun i hi => hf i (mem_insert_of_mem hi))
    simpa only [sum_insert ha] using hsa.add hs

private theorem q3 {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Summable (f i)) :
    (∑' k, ∑ i ∈ s, f i k) = ∑ i ∈ s, ∑' k, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsa : Summable (f a) := hf a (mem_insert_self _ _)
    have hsf (i : ι) (hi : i ∈ s) := hf i (mem_insert_of_mem hi)
    have hs := q1 s f hsf
    simp only [sum_insert ha]
    rw [hsa.tsum_add hs, ih hsf]

private theorem qh (x : ℝ) : Real.exp x = ∑' k : ℕ, x^k / (k.factorial : ℝ) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private noncomputable def q0 (n k : ℕ) : ℝ := (k : ℝ)^n / (k.factorial : ℝ)

private theorem qb (n k : ℕ) :
    q0 (n+1) (k+1) =
      ∑ i ∈ range (n+1), (n.choose i : ℝ)*q0 (n-i) k := by
  have h : (k : ℝ)+1 ≠ 0 := by positivity
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  have hb : ((k : ℝ)+1)^n =
      ∑ i ∈ range (n+1), (n.choose i : ℝ)*(k : ℝ)^(n-i) := by
    rw [add_comm, add_pow]
    simp [mul_comm]
  unfold q0
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ,
    show ((k : ℝ)+1)^n*((k : ℝ)+1)/(((k : ℝ)+1)*(k.factorial : ℝ)) =
      ((k : ℝ)+1)^n/(k.factorial : ℝ) by field_simp <;> ring,
    hb, sum_div]
  apply sum_congr rfl
  intro i _
  ring

private theorem q2 (n : ℕ) : Summable (q0 n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have h : q0 0 = fun k => (1 : ℝ)/(k.factorial : ℝ) := by
        funext k
        simp only [q0,pow_zero]
      rw [h]
      simpa only [one_pow] using Real.summable_pow_div_factorial 1
    | succ n =>
      apply (summable_nat_add_iff 1).mp
      simp only [qb]
      apply q1 (range (n+1)) (fun i k => (n.choose i : ℝ)*q0 (n-i) k)
      intro i hi
      exact (ih (n-i) (by omega)).mul_left _

private theorem qn (n : ℕ) :
    Real.exp 1*(Nat.bell n : ℝ) = ∑' k, q0 n k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [qh, q0]
    | succ n =>
      rw [(q2 (n+1)).tsum_eq_zero_add]
      simp only [q0, Nat.cast_zero, zero_pow (Nat.succ_ne_zero _), zero_div, zero_add]
      change Real.exp 1*(Nat.bell (n+1) : ℝ) = ∑' k, q0 (n+1) (k+1)
      simp only [qb]
      rw [q3 (range (n+1)) (fun i k => (n.choose i : ℝ)*q0 (n-i) k)
        (fun i _ => (q2 (n-i)).mul_left _)]
      simp_rw [Summable.tsum_mul_left _ (q2 _), ← ih _ (Nat.lt_succ_of_le (Nat.sub_le _ _))]
      have h : Iic n = range (n+1) := by
        ext i
        simp only [mem_Iic, mem_range]
        omega
      rw [Nat.bell_succ, h, Nat.cast_sum, mul_sum]
      apply sum_congr rfl
      intro i _
      push_cast
      ring

private noncomputable def q9 {n : ℕ} (v : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, v i * v j * Real.exp (t * (i.val : ℝ) * (j.val : ℝ))

private noncomputable def q4 {n : ℕ} (v : Fin n → ℝ) (t : ℝ) (d : ℕ) : ℝ :=
  (t^d / (d.factorial : ℝ)) * (∑ i, v i * (i.val : ℝ)^d)^2

private theorem q7 {n : ℕ} (v : Fin n → ℝ) (t : ℝ) (d : ℕ) :
    q4 v t d =
      ∑ i, ∑ j, v i * v j * ((t * (i.val : ℝ) * (j.val : ℝ))^d / (d.factorial : ℝ)) := by
  unfold q4
  rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_pow, mul_pow]
  ring

private theorem qc {n : ℕ} (v : Fin n → ℝ) (t : ℝ) :
    Summable (q4 v t) ∧ (∑' d, q4 v t d) = q9 v t := by
  let f (i j : Fin n) (d : ℕ) :=
    v i*v j*((t*(i.val : ℝ)*(j.val : ℝ))^d/(d.factorial : ℝ))
  have hs (i j : Fin n) : Summable (f i j) :=
    (Real.summable_pow_div_factorial _).mul_left _
  have hi (i : Fin n) : Summable (fun d => ∑ j, f i j d) :=
    q1 univ (f i) (fun j _ => hs i j)
  constructor
  · have hf : q4 v t = fun d => ∑ i, ∑ j, f i j d := by
      funext d
      exact q7 v t d
    rw [hf]
    exact q1 univ (fun i d => ∑ j, f i j d) (fun i _ => hi i)
  · simp_rw [q7]
    rw [q3 univ (fun i d => ∑ j, f i j d) (fun i _ => hi i)]
    unfold q9
    apply sum_congr rfl
    intro i _
    rw [q3 univ (f i) (fun j _ => hs i j)]
    apply sum_congr rfl
    intro j _
    dsimp [f]
    rw [Summable.tsum_mul_left _ (Real.summable_pow_div_factorial _), ← qh]

private theorem q6 {n : ℕ} (v : Fin n → ℝ) (t : ℝ) (ht : 0 ≤ t) (d : ℕ) :
    0 ≤ q4 v t d := by
  unfold q4
  exact mul_nonneg (div_nonneg (pow_nonneg ht _) (by positivity)) (sq_nonneg _)

private theorem qd {n : ℕ} (v : Fin n → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ q9 v t := by
  rw [← (qc v t).2]
  exact tsum_nonneg (q6 v t ht)

private theorem qk {n : ℕ} (v : Fin n → ℝ) (t : ℝ) (ht : 0 < t) (hv : v ≠ 0) :
    0 < q9 v t := by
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
  have hpos : 0 < q4 v t d.val := by
    unfold q4
    exact mul_pos (div_pos (pow_pos ht _) (by positivity)) (sq_pos_of_ne_zero hd)
  obtain ⟨hs,he⟩ := qc v t
  rw [←he]
  exact hpos.trans_le (hs.le_tsum d.val (fun j _ => q6 v t ht.le j))

private noncomputable def q5 {n : ℕ} (v : Fin n → ℝ) (r : ℕ) : ℝ :=
  ∑ i, ∑ j, v i * v j * (r : ℝ)^((i.val+j.val+1)^2)

private noncomputable def qm {n : ℕ} (v : Fin n → ℝ) (r : ℕ) (i : Fin n) : ℝ :=
  v i*(r:ℝ)^(i.val^2+2*i.val)

private theorem qa {n : ℕ} (v : Fin n → ℝ) (r : ℕ) (hr : 0 < r) :
    q5 v r = (r:ℝ) * q9 (qm v r) (2*Real.log (r:ℝ)) := by
  unfold q5 q9
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  have harg : 2 * Real.log (r:ℝ) * (i.val:ℝ) * (j.val:ℝ) =
      ((2*i.val*j.val : ℕ) : ℝ)*Real.log (r:ℝ) := by
    push_cast
    ring
  rw [harg, Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hr),
    show (i.val+j.val+1)^2=1+(i.val^2+2*i.val)+(j.val^2+2*j.val)+2*i.val*j.val by ring]
  simp only [pow_add, pow_one, qm]
  ring

private theorem ql {n : ℕ} (v : Fin n → ℝ) : q5 v 0 = 0 := by
  unfold q5
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  have he : (i.val+j.val+1)^2 ≠ 0 := by positivity
  simp [zero_pow he]

private theorem qi {n : ℕ} (v : Fin n → ℝ) (r : ℕ) : 0 ≤ q5 v r := by
  by_cases h : r=0
  · subst r
    rw [ql]
  · rw [qa v r (by omega)]
    have hr : (1:ℝ) ≤ r := by exact_mod_cast (show 1≤r by omega)
    exact mul_nonneg (by positivity)
      (qd _ _ (mul_nonneg (by positivity) (Real.log_nonneg hr)))

private theorem qf {n : ℕ} (v : Fin n → ℝ) (hv : v ≠ 0) : 0 < q5 v 2 := by
  rw [qa v 2 (by decide)]
  have ht : 0 < 2*Real.log ((2:ℕ):ℝ) :=
    mul_pos (by positivity) (Real.log_pos (by norm_num))
  refine mul_pos (by positivity) (qk _ _ ht ?_)
  intro h
  apply hv
  funext i
  have hi := congrFun h i
  change v i * ((2:ℕ):ℝ)^(i.val^2+2*i.val) = 0 at hi
  exact (mul_eq_zero.mp hi).resolve_right (by positivity)

private noncomputable def q8 {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, v i*v j*(Nat.bell ((i.val+j.val+1)^2) : ℝ)

private theorem qg {n : ℕ} (v : Fin n → ℝ) (r : ℕ) :
    q5 v r/(r.factorial : ℝ) =
      ∑ i, ∑ j, v i*v j*q0 ((i.val+j.val+1)^2) r := by
  unfold q5 q0
  rw [sum_div]
  apply sum_congr rfl
  intro i _
  rw [sum_div]
  apply sum_congr rfl
  intro j _
  ring

private theorem qe {n : ℕ} (v : Fin n → ℝ) :
    Summable (fun r => q5 v r/(r.factorial : ℝ)) ∧
      (∑' r, q5 v r/(r.factorial : ℝ)) = Real.exp 1*q8 v := by
  let f (i j : Fin n) (r : ℕ) := v i*v j*q0 ((i.val+j.val+1)^2) r
  have hs (i j : Fin n) : Summable (f i j) := (q2 _).mul_left _
  have hi (i : Fin n) : Summable (fun r => ∑ j, f i j r) :=
    q1 univ (f i) (fun j _ => hs i j)
  constructor
  · simp_rw [qg]
    exact q1 univ (fun i r => ∑ j, f i j r) (fun i _ => hi i)
  · simp_rw [qg]
    rw [q3 univ (fun i r => ∑ j, f i j r) (fun i _ => hi i)]
    unfold q8
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [q3 univ (f i) (fun j _ => hs i j), mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp [f]
    rw [Summable.tsum_mul_left _ (q2 _), ← qn]
    ring

private theorem qj {n : ℕ} (v : Fin n → ℝ) (hv : v ≠ 0) : 0 < q8 v := by
  obtain ⟨hs,ht⟩ := qe v
  have hpos : 0 < q5 v 2/(Nat.factorial 2 : ℝ) := div_pos (qf v hv) (by positivity)
  have hle := hs.le_tsum 2 (fun r _ => div_nonneg (qi v r) (by positivity))
  rw [ht] at hle
  exact (mul_pos_iff_of_pos_left (Real.exp_pos 1)).1 (hpos.trans_le hle)

private theorem bell_det_pos (n : ℕ) : 0 < (hankel n).det := by
  let M := (Int.castRingHom ℝ).mapMatrix (hankel n)
  have he (i j : Fin n) : M i j = (Nat.bell ((i.val+j.val+1)^2) : ℝ) := by
    simp [M, hankel]
  have hp : M.PosDef := by
    try rw [Matrix.posDef_iff_dotProduct_mulVec]
    constructor
    · apply Matrix.IsHermitian.ext
      intro i j
      rw [he,he,add_comm j.val i.val]
      simp
    · intro v hv
      have hform : dotProduct (star v) (M *ᵥ v) = q8 v := by
        unfold dotProduct Matrix.mulVec q8
        apply sum_congr rfl
        intro i _
        change star v i * (∑ j, M i j*v j) = _
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        rw [he]
        simp only [Pi.star_apply, star_trivial]
        ring
      rw [hform]
      exact qj v hv
  have h := hp.det_pos
  have hmap := (Int.castRingHom ℝ).map_det (hankel n)
  change ((hankel n).det : ℝ) = M.det at hmap
  rw [← hmap] at h
  exact_mod_cast h

end OMA.S_oeis_a278903

theorem OMA.solution : type_of% @OMA.S_oeis_a278903.main :=
  OMA.S_oeis_a278903.bell_det_pos
