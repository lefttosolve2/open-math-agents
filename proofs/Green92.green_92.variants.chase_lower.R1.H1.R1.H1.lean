import OMAReductions.R_Green92_green_92_variants_chase_lower_R1_H1_R1
import Mathlib

/-! Concentration of two deletion-trace statistics. The Boolean-cube McDiarmid estimate is adapted from @TheWaler, commit 193d9dd. -/
open Finset Filter BigOperators
open scoped Classical
section McDiarmid

private lemma q1 (x : ℝ) :
    (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
  suffices hpos : ∀ t : ℝ, 0 ≤ t → (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) by
    rcases le_total 0 x with hx | hx
    · exact hpos x hx
    · have h := hpos (-x) (by linarith); simp only [neg_neg, neg_sq] at h; linarith
  intro t ht
  have z0 : ∀ s : ℝ, HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-s)) s := by
    intro s
    have h := (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
    simpa [Function.comp_def] using h
  let h1 : ℝ → ℝ := fun s => s * (Real.exp s + Real.exp (-s)) - (Real.exp s - Real.exp (-s))
  have z1 : ∀ s : ℝ, HasDerivAt h1 (s * (Real.exp s - Real.exp (-s))) s := by
    intro s
    have d1 := Real.hasDerivAt_exp s
    have d2 := z0 s
    have d3 := (hasDerivAt_id s).mul (d1.add d2)
    have d4 := d3.sub (d1.sub d2)
    have z9 : s * (Real.exp s - Real.exp (-s)) =
        (1 * (Real.exp s + Real.exp (-s)) + s * (Real.exp s + -Real.exp (-s))) -
        (Real.exp s - -Real.exp (-s)) := by ring
    rw [z9]; exact d4
  have z13 : MonotoneOn h1 (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (z1 s).continuousAt.continuousWithinAt)
      (fun s _ => (z1 s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [interior_Ici] at hs
    rw [(z1 s).deriv]
    have z51 : Real.exp (-s) ≤ Real.exp s := Real.exp_le_exp.mpr (by linarith [Set.mem_Ioi.mp hs])
    exact mul_nonneg (Set.mem_Ioi.mp hs).le (by linarith)
  have z7 : ∀ s : ℝ, 0 ≤ s → 0 ≤ h1 s := by
    intro s hs
    have h0 : h1 0 = 0 := by simp [h1]
    rw [← h0]
    exact z13 (Set.mem_Ici.mpr le_rfl) hs hs
  let h2 : ℝ → ℝ := fun s => Real.exp (-(s ^ 2 / 2)) * (Real.exp s + Real.exp (-s))
  have z2 : ∀ s : ℝ, HasDerivAt h2 (-Real.exp (-(s ^ 2 / 2)) * h1 s) s := by
    intro s
    have z40 : HasDerivAt (fun u : ℝ => -(u ^ 2 / 2)) (-s) s := by
      have h := ((hasDerivAt_pow 2 s).div_const (2 : ℝ)).neg
      have z9 : -s = -(((2 : ℕ) : ℝ) * s ^ (2 - 1) / 2) := by norm_num
      rw [z9]; exact h
    have de : HasDerivAt (fun u : ℝ => Real.exp (-(u ^ 2 / 2)))
        (Real.exp (-(s ^ 2 / 2)) * (-s)) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-(s ^ 2 / 2))).comp s z40
    have dm := de.mul ((Real.hasDerivAt_exp s).add (z0 s))
    have z9 : -Real.exp (-(s ^ 2 / 2)) * h1 s =
        Real.exp (-(s ^ 2 / 2)) * (-s) * (Real.exp s + Real.exp (-s)) +
        Real.exp (-(s ^ 2 / 2)) * (Real.exp s + -Real.exp (-s)) := by
      simp only [h1]; ring
    rw [z9]; exact dm
  have z14 : AntitoneOn h2 (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun s _ => (z2 s).continuousAt.continuousWithinAt)
      (fun s _ => (z2 s).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [interior_Ici] at hs
    rw [(z2 s).deriv]
    have z54 := z7 s (Set.mem_Ioi.mp hs).le
    have z29 : 0 ≤ Real.exp (-(s ^ 2 / 2)) := (Real.exp_pos _).le
    nlinarith
  have z19 : h2 t ≤ h2 0 := z14 (Set.mem_Ici.mpr le_rfl) ht ht
  have z41 : h2 0 = 2 := by simp [h2]; norm_num
  rw [z41] at z19
  have z52 : Real.exp (t ^ 2 / 2) * h2 t ≤ Real.exp (t ^ 2 / 2) * 2 :=
    mul_le_mul_of_nonneg_left z19 (Real.exp_pos _).le
  have z38 : Real.exp (t ^ 2 / 2) * h2 t = Real.exp t + Real.exp (-t) := by
    simp only [h2, ← mul_assoc, ← Real.exp_add]; simp
  linarith

private lemma q2 :
    ∀ (k : ℕ) (f : (Fin k → Bool) → ℝ) (c : Fin k → ℝ),
      (∀ ω i, |f ω - f (Function.update ω i (!ω i))| ≤ c i) →
      ∀ s : ℝ,
        (∑ ω : Fin k → Bool, Real.exp (s * (f ω - (∑ ω' : Fin k → Bool, f ω') / (2 : ℝ) ^ k))) /
            (2 : ℝ) ^ k ≤
          Real.exp (s ^ 2 / 8 * ∑ i : Fin k, (c i) ^ 2)
  | 0, f, c, _, s => by
    simp
  | k + 1, f, c, hdiff, s => by
    let e : (Fin (k + 1) → Bool) ≃ Bool × (Fin k → Bool) :=
      { toFun := fun ω => (ω 0, Fin.tail ω)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun ω => Fin.cons_self_tail ω
        right_inv := fun ⟨b, ω'⟩ => Prod.ext (by simp) (by simp) }
    have z10 : ∀ F : (Fin (k + 1) → Bool) → ℝ,
        ∑ ω : Fin (k + 1) → Bool, F ω =
          ∑ ω' : Fin k → Bool, (F (Fin.cons true ω') + F (Fin.cons false ω')) := by
      intro F
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [e, Equiv.coe_fn_symm_mk]
      rw [← Finset.sum_add_distrib]
    let g : (Fin k → Bool) → ℝ := fun ω' => (f (Fin.cons true ω') + f (Fin.cons false ω')) / 2
    let δ : (Fin k → Bool) → ℝ := fun ω' => (f (Fin.cons true ω') - f (Fin.cons false ω')) / 2
    let μ : ℝ := (∑ ω : Fin (k + 1) → Bool, f ω) / (2 : ℝ) ^ (k + 1)
    have z47 : (∑ ω' : Fin k → Bool, g ω') / (2 : ℝ) ^ k = μ := by
      simp only [μ, g, z10 f, ← Finset.sum_div, pow_succ]; ring
    have z20 : ∀ ω' : Fin k → Bool, |δ ω'| ≤ c 0 / 2 := by
      intro ω'
      have z15 : Function.update (Fin.cons (α := fun _ => Bool) true ω') 0
            (!(Fin.cons (α := fun _ => Bool) true ω' 0)) =
          Fin.cons (α := fun _ => Bool) false ω' := by
        ext i; refine Fin.cases (by simp) (fun j => by simp [Fin.succ_ne_zero]) i
      have h0 := hdiff (Fin.cons (α := fun _ => Bool) true ω') 0
      rw [z15] at h0
      simp only [δ, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have z22 : ∀ ω' j, |g ω' - g (Function.update ω' j (!ω' j))| ≤ c j.succ := by
      intro ω' j
      have z30 : ∀ b : Bool,
          Fin.cons (α := fun _ => Bool) b (Function.update ω' j (!ω' j)) =
            Function.update (Fin.cons (α := fun _ => Bool) b ω') j.succ
              (!(Fin.cons (α := fun _ => Bool) b ω' j.succ)) := by
        intro b; ext i
        refine Fin.cases (by simp [Ne.symm (Fin.succ_ne_zero _)]) (fun m => ?_) i
        simp only [Fin.cons_succ]
        by_cases hm : m = j
        · subst hm; simp
        · have z45 : m.succ ≠ j.succ := fun h => hm (Fin.succ_injective _ h)
          simp [hm, z45]
      have ht := hdiff (Fin.cons true ω') j.succ
      have hf := hdiff (Fin.cons false ω') j.succ
      rw [← z30 true] at ht; rw [← z30 false] at hf
      have z36 : g ω' - g (Function.update ω' j (!ω' j)) =
          ((f (Fin.cons true ω') - f (Fin.cons true (Function.update ω' j (!ω' j)))) +
           (f (Fin.cons false ω') - f (Fin.cons false (Function.update ω' j (!ω' j))))) / 2 := by
        simp only [g]; ring
      rw [z36, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have z53 := abs_add_le
        (f (Fin.cons true ω') - f (Fin.cons true (Function.update ω' j (!ω' j))))
        (f (Fin.cons false ω') - f (Fin.cons false (Function.update ω' j (!ω' j))))
      linarith
    have z27 : ∀ ω' : Fin k → Bool,
        (Real.exp (s * (f (Fin.cons true ω') - μ)) +
         Real.exp (s * (f (Fin.cons false ω') - μ))) / 2 ≤
          Real.exp (s ^ 2 / 8 * (c 0) ^ 2) * Real.exp (s * (g ω' - μ)) := by
      intro ω'
      have ht : s * (f (Fin.cons true ω') - μ) = s * (g ω' - μ) + s * δ ω' := by
        simp only [g, δ]; ring
      have hf : s * (f (Fin.cons false ω') - μ) = s * (g ω' - μ) + -(s * δ ω') := by
        simp only [g, δ]; ring
      rw [ht, hf, Real.exp_add, Real.exp_add, ← mul_add, mul_div_assoc]
      have z42 := q1 (s * δ ω')
      have z25 : (s * δ ω') ^ 2 / 2 ≤ s ^ 2 / 8 * (c 0) ^ 2 := by
        have h1 : (δ ω') ^ 2 ≤ (c 0 / 2) ^ 2 := by
          rw [← sq_abs (δ ω')]
          exact sq_le_sq' (by linarith [abs_nonneg (δ ω'), z20 ω']) (z20 ω')
        nlinarith [sq_nonneg s]
      have z21 : Real.exp ((s * δ ω') ^ 2 / 2) ≤ Real.exp (s ^ 2 / 8 * (c 0) ^ 2) :=
        Real.exp_le_exp.mpr z25
      calc Real.exp (s * (g ω' - μ)) * ((Real.exp (s * δ ω') + Real.exp (-(s * δ ω'))) / 2)
          ≤ Real.exp (s * (g ω' - μ)) * Real.exp (s ^ 2 / 8 * (c 0) ^ 2) :=
            mul_le_mul_of_nonneg_left (le_trans z42 z21) (Real.exp_pos _).le
        _ = Real.exp (s ^ 2 / 8 * (c 0) ^ 2) * Real.exp (s * (g ω' - μ)) := mul_comm _ _
    have z28 := q2 k g (fun j => c j.succ) z22 s
    rw [z47] at z28
    have z11 :
        (∑ ω : Fin (k + 1) → Bool, Real.exp (s * (f ω - μ))) / (2 : ℝ) ^ (k + 1) =
          (∑ ω' : Fin k → Bool,
            (Real.exp (s * (f (Fin.cons true ω') - μ)) +
             Real.exp (s * (f (Fin.cons false ω') - μ))) / 2) / (2 : ℝ) ^ k := by
      rw [z10, ← Finset.sum_div, pow_succ]; ring
    rw [z11]
    calc (∑ ω' : Fin k → Bool,
            (Real.exp (s * (f (Fin.cons true ω') - μ)) +
             Real.exp (s * (f (Fin.cons false ω') - μ))) / 2) / (2 : ℝ) ^ k
        ≤ (∑ ω' : Fin k → Bool,
            Real.exp (s ^ 2 / 8 * (c 0) ^ 2) * Real.exp (s * (g ω' - μ))) / (2 : ℝ) ^ k := by
            gcongr with ω' _; exact z27 ω'
      _ = Real.exp (s ^ 2 / 8 * (c 0) ^ 2) *
            ((∑ ω' : Fin k → Bool, Real.exp (s * (g ω' - μ))) / (2 : ℝ) ^ k) := by
            rw [← Finset.mul_sum, mul_div_assoc]
      _ ≤ Real.exp (s ^ 2 / 8 * (c 0) ^ 2) *
            Real.exp (s ^ 2 / 8 * ∑ j : Fin k, (c j.succ) ^ 2) :=
            mul_le_mul_of_nonneg_left z28 (Real.exp_pos _).le
      _ = Real.exp (s ^ 2 / 8 * ∑ i : Fin (k + 1), (c i) ^ 2) := by
            rw [← Real.exp_add, Fin.sum_univ_succ]; congr 1; ring

private lemma q3 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (c : ι → ℝ)
    (hdiff : ∀ ω i, |f ω - f (Function.update ω i (!ω i))| ≤ c i)
    {lam : ℝ} (hlam : 0 ≤ lam) (hS2 : 0 < ∑ i : ι, (c i) ^ 2) :
    ((Finset.univ.filter (fun ω : ι → Bool =>
        f ω ≤ (∑ ω' : ι → Bool, f ω') / (2 : ℝ) ^ Fintype.card ι - lam)).card : ℝ) /
        (2 : ℝ) ^ Fintype.card ι ≤
      Real.exp (-2 * lam ^ 2 / ∑ i : ι, (c i) ^ 2) := by
  let μ : ℝ := (∑ ω' : ι → Bool, f ω') / (2 : ℝ) ^ Fintype.card ι
  let e := Fintype.equivFin ι
  let k := Fintype.card ι
  let f' : (Fin k → Bool) → ℝ := fun ω => f (ω ∘ e)
  let c' : Fin k → ℝ := fun j => c (e.symm j)
  have z24 : ∀ ω j, |f' ω - f' (Function.update ω j (!ω j))| ≤ c' j := by
    intro ω j
    have z15 : Function.update ω j (!ω j) ∘ e =
        Function.update (ω ∘ e) (e.symm j) (!((ω ∘ e) (e.symm j))) := by
      ext x; simp only [Function.comp_apply]
      by_cases hx : x = e.symm j
      · subst hx; simp
      · have z29 : e x ≠ j := fun h => hx (by rw [← h, Equiv.symm_apply_apply])
        simp [hx, z29]
    simpa only [f', c', z15] using hdiff (ω ∘ e) (e.symm j)
  let z6 : (Fin k → Bool) ≃ (ι → Bool) := Equiv.arrowCongr e.symm (Equiv.refl Bool)
  have z3 : ∀ (ω : Fin k → Bool), z6 ω = ω ∘ e := fun ω => by ext x; simp [z6]
  have z46 : (∑ ω : Fin k → Bool, f' ω) / (2 : ℝ) ^ k = μ := by
    simp only [μ, f', k]; congr 1
    rw [← Equiv.sum_comp z6]
    exact Finset.sum_congr rfl (fun ω _ => by rw [z3])
  have z33 : ∑ j : Fin k, (c' j) ^ 2 = ∑ i : ι, (c i) ^ 2 :=
    Equiv.sum_comp e.symm (fun i => (c i) ^ 2)
  let S2 : ℝ := ∑ i : ι, (c i) ^ 2
  let s : ℝ := -4 * lam / S2
  have z26 : s ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hS2.le
  have z35 : (∑ ω : ι → Bool, Real.exp (s * (f ω - μ))) / (2 : ℝ) ^ k ≤
      Real.exp (s ^ 2 / 8 * S2) := by
    have h := q2 k f' c' z24 s
    rw [z46, z33] at h
    have z23 : ∑ ω : Fin k → Bool, Real.exp (s * (f' ω - μ)) =
        ∑ ω : ι → Bool, Real.exp (s * (f ω - μ)) := by
      rw [← Equiv.sum_comp z6]
      exact Finset.sum_congr rfl (fun ω _ => by simp only [f', z3])
    rwa [z23] at h
  let B := Finset.univ.filter (fun ω : ι → Bool => f ω ≤ μ - lam)
  have z39 : (B.card : ℝ) * Real.exp (4 * lam ^ 2 / S2) ≤
      ∑ ω : ι → Bool, Real.exp (s * (f ω - μ)) := by
    calc (B.card : ℝ) * Real.exp (4 * lam ^ 2 / S2)
        = ∑ _ω ∈ B, Real.exp (4 * lam ^ 2 / S2) := by simp
      _ ≤ ∑ ω ∈ B, Real.exp (s * (f ω - μ)) := by
          refine Finset.sum_le_sum (fun ω hω => Real.exp_le_exp.mpr ?_)
          have hf : f ω - μ ≤ -lam := by linarith [(Finset.mem_filter.mp hω).2]
          have h1 : s * (-lam) ≤ s * (f ω - μ) := mul_le_mul_of_nonpos_left hf z26
          have h2 : s * (-lam) = 4 * lam ^ 2 / S2 := by simp only [s]; ring
          linarith
      _ ≤ ∑ ω : ι → Bool, Real.exp (s * (f ω - μ)) :=
          Finset.sum_le_univ_sum_of_nonneg (fun ω => (Real.exp_pos _).le)
  have z34 : ((B.card : ℝ) / (2 : ℝ) ^ k) * Real.exp (4 * lam ^ 2 / S2) ≤
      Real.exp (s ^ 2 / 8 * S2) := by
    have z18 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ z18]
    have z49 := (div_le_iff₀ z18).mp z35
    linarith
  have z12 : 0 < Real.exp (4 * lam ^ 2 / S2) := Real.exp_pos _
  calc (B.card : ℝ) / (2 : ℝ) ^ k
      ≤ Real.exp (s ^ 2 / 8 * S2) / Real.exp (4 * lam ^ 2 / S2) := (le_div_iff₀ z12).mpr z34
    _ = Real.exp (s ^ 2 / 8 * S2 - 4 * lam ^ 2 / S2) := (Real.exp_sub _ _).symm
    _ = Real.exp (-2 * lam ^ 2 / S2) := by
        congr 1; simp only [s]; field_simp [hS2.ne']; ring

end McDiarmid
open Finset Filter Real
open scoped Topology

namespace Green92Typical

private def q4 : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | a::b::xs => (if a=false ∧ b=true then 1 else 0)+q4 (b::xs)

private lemma q5 (xs : List Bool) : (xs.zip xs.tail).count (false,true)=q4 xs := by
  match xs with
  | [] | [_] => simp [q4]
  | a::b::xs =>
    have ih := q5 (b::xs)
    cases a <;> cases b <;> simp_all [List.zip_cons_cons,List.count_cons,q4,Nat.add_comm]

private def q6 : List Bool → ℝ
  | true :: _ => 1
  | _ => 0

private lemma q7 (w : List Bool) : 0 ≤ q6 w ∧ q6 w ≤ 1 := by
  cases w with
  | nil => norm_num [q6]
  | cons b w => cases b <;> norm_num [q6]
private noncomputable def q8 (w:List Bool) : ℝ := (q4 w:ℝ) + q6 w/3

private noncomputable def avg : List Bool → (List Bool → ℝ) → ℝ
  | [],F => F []
  | b::bs,F => avg bs (fun z => (F z+F (b::z))/2)

private lemma q9 (w:List Bool) (F:List Bool→ℝ) (c:ℝ) :
    avg w (fun z => F z+c)=avg w F+c := by
  induction w generalizing F with
  | nil => rfl
  | cons b w ih =>
    rw [avg,avg,←ih]
    congr 1
    funext z; ring

private lemma q10 (w:List Bool) (F G:List Bool→ℝ) (h:∀z,F z≤G z) :
    avg w F ≤ avg w G := by
  induction w generalizing F G with
  | nil => exact h _
  | cons b w ih =>
    apply ih
    intro z
    exact div_le_div_of_nonneg_right (add_le_add (h z) (h (b::z))) (by norm_num)

private lemma q11 (w:List Bool) :
    avg (false::true::w) q8=avg w q8+1/3 := by
  rw [avg,avg,←q9]
  congr 1
  funext z
  cases z with
  | nil => norm_num [q8,q6,q4,avg]
  | cons a z =>
    cases a <;> simp [q8,q6,q4] <;> ring

private lemma q12 (w:List Bool) :
    avg w q8≤avg (true::w) q8 ∧ avg (true::w) q8≤avg w q8+1/6 := by
  rw [avg,←q9]
  constructor <;> apply q10 <;> intro z <;>
    cases z with
    | nil => norm_num [q8,q6,q4]
    | cons a z => cases a <;> simp [q8,q6,q4] <;> linarith

private def q13 : ℕ→List Bool→List Bool
  | 0,z => z
  | n+1,z => false::true::q13 n z

private lemma q14 (n:ℕ) (z:List Bool) : avg (q13 n z) q8=avg z q8+(n:ℝ)/3 := by
  induction n with
  | zero => simp [q13]
  | succ n ih => rw [q13,q11,ih]; push_cast; ring

private lemma q15 (a b:ℕ) :
    |avg (q13 a (true::q13 b [])) (fun w => (q4 w:ℝ)) - (a+b:ℕ)/3|≤1 := by
  let w := q13 a (true::q13 b [])
  have hp := q14 a (true::q13 b [])
  have he := q12 (q13 b [])
  rw [q14] at he
  have ep : avg [] q8=0 := by norm_num [avg,q8,q4,q6]
  rw [ep] at he
  have z55 : avg w (fun z => (q4 z:ℝ))≤avg w q8 := by
    apply q10
    intro z
    dsimp [q8]
    linarith [(q7 z).1,(q7 z).2]
  have up : avg w q8≤avg w (fun z => (q4 z:ℝ))+1/3 := by
    rw [←q9]
    apply q10
    intro z
    dsimp [q8]
    linarith [(q7 z).1,(q7 z).2]
  change avg w q8=_ at hp
  change |avg w (fun z => (q4 z:ℝ)) - _|≤1
  push_cast
  rw [abs_le]
  constructor <;> linarith [he.1,he.2]

private lemma q16 (w:List Bool) :
    avg w (fun z => (z.length:ℝ))=(w.length:ℝ)/2 := by
  induction w with
  | nil => simp [avg]
  | cons b w ih =>
    rw [avg]
    have id : (fun z:List Bool => ((z.length:ℝ)+((b::z).length:ℝ))/2) =
      fun z => (z.length:ℝ)+1/2 := by funext z; simp; ring
    rw [id,q9,ih]; simp; ring

private lemma q17 (a b:List Bool) (x:Bool) :
    q4 (a++x::b)=q4 (a++b) ∨ q4 (a++x::b)=q4 (a++b)+1 := by
  induction a with
  | nil =>
    cases b with
    | nil => simp [q4]
    | cons y b => cases x <;> cases y <;> simp [q4,Nat.add_comm]
  | cons h a ih =>
    cases a with
    | nil =>
      cases b with
      | nil => cases h <;> cases x <;> simp [q4]
      | cons y b => cases h <;> cases x <;> cases y <;> simp [q4,Nat.add_comm]
    | cons y a =>
      simp only [List.cons_append,q4] at ih ⊢
      omega

private def q18 {n:ℕ} (W ω : Fin n → Bool) : List Bool :=
  ((List.finRange n).filter ω).map W

private lemma q19 {n:ℕ} (W:Fin (n+1)→Bool) (b:Bool) (ω:Fin n→Bool) :
    q18 W (Fin.cons b ω) =
      if b then W 0 :: q18 (Fin.tail W) ω else q18 (Fin.tail W) ω := by
  cases b <;> simp [q18,List.finRange_succ,List.filter_map,List.map_map,Fin.tail,Function.comp_def]

private lemma q20 {n:ℕ} (W:Fin n→Bool) (F:List Bool→ℝ) :
    (∑ ω : Fin n → Bool,F (q18 W ω))/(2:ℝ)^n = avg (List.ofFn W) F := by
  induction n generalizing F with
  | zero => simp [avg,q18]
  | succ n ih =>
    let e : (Fin (n+1)→Bool) ≃ Bool × (Fin n→Bool) := {
      toFun := fun ω => (ω 0,Fin.tail ω)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := Fin.cons_self_tail
      right_inv := fun ⟨b,ω⟩ => Prod.ext (by simp) (by simp) }
    rw [←Equiv.sum_comp e.symm,Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [e,Equiv.coe_fn_symm_mk,q19,if_true,if_false,Bool.false_eq_true]
    rw [←sum_add_distrib,List.ofFn_succ,avg,←ih _ (fun z => (F z+F (W 0::z))/2)]
    simp only [←sum_div,pow_succ,div_div]
    rw [mul_comm (2:ℝ) (2^n)]
    congr 1
    apply sum_congr rfl
    intro j _
    exact add_comm _ _

private lemma q21 {ι:Type*} [DecidableEq ι] (l:List ι) (nd:l.Nodup) (W ω:ι→Bool) (i:ι) :
    let g := fun σ : ι→Bool => (l.filter σ).map W
    g ω=g (Function.update ω i (!ω i)) ∨ ∃ a b:List Bool,
    (g ω=a++W i::b ∧ g (Function.update ω i (!ω i))=a++b) ∨
    (g ω=a++b ∧ g (Function.update ω i (!ω i))=a++W i::b) := by
  intro g
  by_cases hi : i∈l
  · obtain ⟨u,v,h⟩ := List.append_of_mem hi
    subst l
    simp only [List.nodup_append,List.nodup_cons] at nd
    have hu : i∉u := fun h => nd.2.2 i h i (by simp) rfl
    have hv := nd.2.1.1
    have z4 (t:List ι) (nt:i∉t) (b:Bool) : t.filter (Function.update ω i b)=t.filter ω := by
      apply List.filter_congr
      intro x hx
      rw [Function.update_of_ne (show x≠i by intro he; subst x; exact nt hx)]
    right
    refine ⟨(u.filter ω).map W,(v.filter ω).map W,?_⟩
    cases hω : ω i <;> simp [g,List.filter_append,List.map_append,z4 u hu,z4 v hv,hω]
  · left
    dsimp only [g]
    congr 1
    apply List.filter_congr
    intro j hj
    rw [Function.update_of_ne (show j≠i by intro he; subst j; exact hi hj)]

end Green92Typical

namespace Green92Typical
private lemma q22 (a:ℕ) (z:List Bool) : (q13 a z).length=2*a+z.length := by
  induction a with
  | zero => simp [q13]
  | succ a ih => simp only [q13,List.length_cons,ih]; omega

private lemma q23 (a:ℕ) (z:List Bool) (j:ℕ) (hj:j<2*a) :
    (q13 a z)[j]? = some (decide (j%2=1)) := by
  induction a generalizing j with
  | zero => omega
  | succ a ih =>
    cases j with
    | zero => simp [q13]
    | succ j =>
      cases j with
      | zero => simp [q13]
      | succ j =>
        simp only [q13,List.getElem?_cons_succ]
        rw [ih j (by omega)]
        simp [show (j+1+1)%2 = j%2 by omega]

private lemma q24 (a:ℕ) (z:List Bool) (j:ℕ) :
    (q13 a z)[2*a+j]? = z[j]? := by
  induction a with
  | zero => simp [q13]
  | succ a ih =>
    rw [show 2*(a+1)+j=(2*a+j)+1+1 by omega]
    simpa only [q13,List.getElem?_cons_succ] using ih

private lemma q25 (n b:ℕ) (hm:n%4=3) (hb:b≤2*(n/4)+1) :
    let W (i:Fin n) : Bool := decide (i.val%2=if i.val<2*b then 1 else 0)
    List.ofFn W = q13 b (true::q13 (2*(n/4)+1-b) []) := by
  intro W
  let c := 2*(n/4)+1-b
  have nn : n=2*b+1+2*c := by dsimp [c]; omega
  change _ = q13 b (true::q13 c [])
  apply List.ext_getElem
  · simp only [List.length_ofFn,q22,List.length_cons,List.length_nil]; omega
  · intro j z43 z44
    rw [List.getElem_ofFn]
    change decide (j%2=if j<2*b then 1 else 0)=_
    apply Option.some.inj
    rw [←List.getElem?_eq_getElem z44]
    by_cases jj : j<2*b
    · rw [if_pos jj,q23 b _ j jj]
    · rw [if_neg jj]
      by_cases je : j=2*b
      · subst j
        rw [←Nat.add_zero (2*b),q24]
        simp
      · obtain ⟨l,el⟩ : ∃ l, j=2*b+(l+1) := ⟨j-2*b-1,by omega⟩
        have hl : l<2*c := by rw [List.length_ofFn] at z43; omega
        rw [el,q24,List.getElem?_cons_succ,q23 c [] l hl]
        simp; omega

private lemma q26 {n:ℕ} (W:Fin n→Bool) (ω:Fin n→Bool) (i:Fin n) :
    |((q18 W ω).length:ℝ)-((q18 W (Function.update ω i (!ω i))).length:ℝ)|≤1 ∧
    |(q4 (q18 W ω):ℝ)-(q4 (q18 W (Function.update ω i (!ω i))):ℝ)|≤1 := by
  have a := q21 (List.finRange n) (List.nodup_finRange n) W ω i
  change q18 W ω=q18 W (Function.update ω i (!ω i)) ∨ _ at a
  rcases a with e|⟨u,v,e|e⟩
  · simp [e]
  all_goals
    rcases e with ⟨e₁,e₂⟩
    dsimp only at e₁ e₂
    change q18 W ω=_ at e₁
    change q18 W (Function.update ω i (!ω i))=_ at e₂
    rw [e₁,e₂]
    simp only [List.length_append,List.length_cons,Nat.cast_add,Nat.cast_one]
    rcases q17 u v (W i) with e|e <;> rw [e] <;> push_cast <;> constructor <;> rw [abs_le] <;> constructor <;> linarith

private lemma q27 {n:ℕ} (hn:0<n) (f:(Fin n→Bool)→ℝ) (c d:ℝ) (hd:4≤d)
    (hdiff:∀ ω i,|f ω-f (Function.update ω i (!ω i))|≤1)
    (cent: |(∑ ω:Fin n→Bool,f ω)/(2:ℝ)^n-c|≤2) :
    ((univ.filter (fun ω : Fin n→Bool => d < |f ω-c|)).card:ℝ)/(2:ℝ)^n ≤
      2*exp (-2*(d/2)^2/n) := by
  classical
  let μ := (∑ ω:Fin n→Bool,f ω)/(2:ℝ)^n
  let A := univ.filter (fun ω:Fin n→Bool => f ω≤μ-d/2)
  let B := univ.filter (fun ω:Fin n→Bool => -f ω≤ -μ-d/2)
  have s2 : (∑ _i:Fin n,(1:ℝ)^2)=n := by simp
  have z31 : 0<(∑ _i:Fin n,(1:ℝ)^2) := by rw [s2]; exact_mod_cast hn
  have left : (A.card:ℝ)/(2:ℝ)^n≤exp (-2*(d/2)^2/n) := by
    simpa only [A,μ,Fintype.card_fin,s2] using q3 f (fun _=>1) hdiff
      (by linarith : 0≤d/2) z31
  have z32 : ∀ ω i,|-f ω- -f (Function.update ω i (!ω i))|≤1 := by
    intro ω i
    rw [show -f ω- -f (Function.update ω i (!ω i)) = -(f ω-f (Function.update ω i (!ω i))) by ring, abs_neg]; exact hdiff ω i
  have right : (B.card:ℝ)/(2:ℝ)^n≤exp (-2*(d/2)^2/n) := by
    simpa only [B,μ,Fintype.card_fin,s2,sum_neg_distrib,neg_div] using
      q3 (fun ω=> -f ω) (fun _=>1) z32 (by linarith : 0≤d/2) z31
  have sub : univ.filter (fun ω:Fin n→Bool => d < |f ω-c|) ⊆ A∪B := by
    intro ω h
    have o := (mem_filter.mp h).2
    change |μ-c|≤2 at cent
    rw [abs_le] at cent
    rw [lt_abs] at o
    apply mem_union.mpr
    rcases o with o|o
    · right; exact mem_filter.mpr ⟨mem_univ _,by linarith⟩
    · left; exact mem_filter.mpr ⟨mem_univ _,by linarith⟩
  have z5 := (card_le_card sub).trans (card_union_le A B)
  have vv := (Nat.cast_le (α:=ℝ)).mpr z5
  rw [Nat.cast_add] at vv
  have v := div_le_div_of_nonneg_right vv (show 0≤(2:ℝ)^n by positivity)
  rw [add_div] at v
  linarith

end Green92Typical


namespace Green92Typical
private noncomputable def q28 {n:ℕ} : (Fin n→Bool) ≃ Finset (Fin n) where
  toFun ω := univ.filter (fun i => ω i = true)
  invFun S i := decide (i∈S)
  left_inv ω := by funext i; simp
  right_inv S := by ext i; simp

private lemma q29 {n:ℕ} (W:Fin n→Bool) (A:Finset (List Bool)) :
    (∑ w∈A,((univ.filter (fun S : Finset (Fin n) => Green92.trace W S=w)).card:ℝ)/Fintype.card (Finset (Fin n))) =
      ((univ.filter (fun ω:Fin n→Bool => q18 W ω∈A)).card:ℝ)/(2:ℝ)^n := by
  classical
  rw [←sum_div,←Nat.cast_sum,sum_card_fiberwise_eq_card_filter]
  have eq (ω:Fin n→Bool) : Green92.trace W (q28 ω)=q18 W ω := by
    simp [q28,Green92.trace,q18]
  have ex : ((univ.filter (fun ω : Fin n→Bool => q18 W ω∈A)).map q28.toEmbedding) =
      univ.filter (fun S : Finset (Fin n) => Green92.trace W S∈A) := by
    ext S
    simp only [Finset.mem_map,mem_filter,mem_univ,true_and,Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨ω,h,rfl⟩; rwa [eq]
    · intro h; refine ⟨q28.symm S,?_,q28.apply_symm_apply S⟩
      simpa only [←eq,Equiv.apply_symm_apply] using h
  rw [←ex,card_map]
  simp

private lemma q30 (n k:ℕ) (kn:n=4*k+3) (hk:100≤log (k:ℝ)) (k7:7≤k) :
    let d := sqrt k*log k
    4≤d ∧ exp (-2*(d/2)^2/n) ≤ 1/(n:ℝ)^2 ∧
      1/(n:ℝ)^2 ≤ (log n)^7/(n:ℝ)^(3/2:ℝ) := by
  intro d
  have z8 : 0<(k:ℝ) := by exact_mod_cast (by omega : 0<k)
  have z16 : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have kk : (7:ℝ)≤k := by exact_mod_cast k7
  have nn : (n:ℝ)≤(k:ℝ)^2 := by
    rw [kn]; push_cast; nlinarith [mul_nonneg (show 0≤(k:ℝ)-7 by linarith) z8.le]
  have n7 : (n:ℝ)≤7*(k:ℝ) := by rw [kn]; push_cast; linarith
  have ln : log (n:ℝ)≤2*log (k:ℝ) := by
    simpa [log_pow] using Real.log_le_log z16 nn
  have z37 : 1≤log (n:ℝ) := by
    have nk : (k:ℝ)≤n := by exact_mod_cast (by omega : k≤n)
    linarith [log_le_log z8 nk]
  have s1 : 1 ≤ Real.sqrt (k:ℝ) := (Real.one_le_sqrt).mpr (by linarith)
  have z17 : 4≤d := by dsimp [d]; nlinarith [mul_le_mul_of_nonneg_right s1 (by linarith : 0≤log (k:ℝ))]
  refine ⟨z17,?_,?_⟩
  · have z50 : 2*log (n:ℝ) * n ≤ 2*(d/2)^2 := by
      calc _ ≤ (4*log (k:ℝ))*(7*(k:ℝ)) := by exact mul_le_mul (by linarith) n7 z16.le (by linarith)
           _ ≤ _ := by
              dsimp [d]
              have x : 56*log (k:ℝ) ≤ log (k:ℝ)^2 := by nlinarith [mul_nonneg (show 0≤log (k:ℝ)-56 by linarith) (show 0≤log (k:ℝ) by linarith)]
              have y := mul_le_mul_of_nonneg_right x z8.le
              rw [div_pow,mul_pow,Real.sq_sqrt z8.le]
              linarith
    calc exp (-2*(d/2)^2/n) ≤ exp (-(2*log (n:ℝ))) := by
          apply exp_le_exp.mpr
          apply (div_le_iff₀ z16).mpr
          linarith
         _ = _ := by rw [Real.exp_neg,show 2*log (n:ℝ)=log ((n:ℝ)^2) by rw [log_pow]; norm_num,
            Real.exp_log (by positivity),one_div]
  · have nr : 1≤(n:ℝ) := by exact_mod_cast (by omega : 1≤n)
    have z48 : (n:ℝ)^(3/2:ℝ)≤(n:ℝ)^2 := by
      rw [←Real.rpow_natCast (n:ℝ) 2]
      apply Real.rpow_le_rpow_of_exponent_le nr
      norm_num
    exact div_le_div₀ (pow_nonneg (by linarith) 7) (one_le_pow₀ z37) (by positivity) z48

private theorem typical :
    ∃ C:ℝ, 0<C ∧ ∀ᶠ n:ℕ in atTop,n%4=3 →
    let k := n/4
    let W (b:ℕ) (i:Fin n) : Bool := decide (i.val%2=if i.val<2*b then 1 else 0)
    let p (b:ℕ) (w:List Bool) := ((univ.filter (fun S:Finset (Fin n) => Green92.trace (W b) S=w)).card:ℝ)/Fintype.card (Finset (Fin n))
    let T := univ.image (Green92.trace (W k)) ∪ univ.image (Green92.trace (W (k+1)))
    let E (w:List Bool) := |(w.length:ℝ)-2*k|≤ sqrt k*log k ∧
      |(((w.zip w.tail).count (false,true):ℕ):ℝ)-2*k/3|≤ sqrt k*log k
    ∑ w∈T.filter (fun w=>¬E w),(p k w+p (k+1) w) ≤ C*(log n)^7/(n:ℝ)^(3/2:ℝ) := by
  classical
  refine ⟨8,by norm_num,?_⟩
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 100)
  filter_upwards [eventually_ge_atTop (4*(K+7))] with n hn
  intro hm k W p T E
  let d := sqrt k*log k
  have kn : n=4*k+3 := by dsimp [k]; omega
  have hk : 100≤log (k:ℝ) := hK k (by omega)
  have h7 : 7≤k := by omega
  obtain ⟨z17,small,smaller⟩ := q30 n k kn hk h7
  have h (b:ℕ) (hb:b≤2*k+1) :
      ∑ w∈T.filter (fun w=>¬E w),p b w ≤ 4*(1/(n:ℝ)^2) := by
    rw [show (∑ w∈T.filter (fun w=>¬E w),p b w)=_ from q29 (W b) (T.filter (fun w=>¬E w))]
    let g (ω:Fin n→Bool) := q18 (W b) ω
    let f (ω:Fin n→Bool) := ((g ω).length:ℝ)
    let a (ω:Fin n→Bool) := (q4 (g ω):ℝ)
    have lf : |(∑ ω,f ω)/(2:ℝ)^n-2*k|≤2 := by
      change |(∑ ω:Fin n→Bool,((q18 (W b) ω).length:ℝ))/(2:ℝ)^n-2*k|≤2
      rw [q20 (W b) (fun z => (z.length:ℝ)),q16,List.length_ofFn,kn]
      push_cast
      rw [abs_le]; constructor <;> linarith
    have ar : |(∑ ω,a ω)/(2:ℝ)^n-2*k/3|≤2 := by
      change |(∑ ω:Fin n→Bool,(q4 (q18 (W b) ω):ℝ))/(2:ℝ)^n-2*k/3|≤2
      rw [q20 (W b) (fun z => (q4 z:ℝ)),q25 n b hm hb]
      have hh := q15 b (2*k+1-b)
      change _≤2
      have eq : b + (2*k+1-b) = 2*k+1 := by omega
      rw [eq,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hh
      rw [abs_le] at hh ⊢
      constructor <;> linarith [hh.1,hh.2]
    have L := q27 (by omega : 0<n) f (2*k) d z17 (fun ω i => (q26 (W b) ω i).1) lf
    have A := q27 (by omega : 0<n) a (2*k/3) d z17 (fun ω i => (q26 (W b) ω i).2) ar
    let X := univ.filter (fun ω:Fin n→Bool=>d < |f ω-2*k|)
    let Y := univ.filter (fun ω:Fin n→Bool=>d < |a ω-2*k/3|)
    have sub : univ.filter (fun ω:Fin n→Bool=>g ω∈T.filter (fun w=>¬E w)) ⊆ X∪Y := by
      intro ω hω
      have he := (mem_filter.mp (mem_filter.mp hω).2).2
      dsimp only [E] at he
      rw [q5] at he
      change ¬(|f ω-2*k|≤d ∧ |a ω-2*k/3|≤d) at he
      apply mem_union.mpr
      by_cases hl : |f ω-2*k|≤d
      · exact Or.inr (mem_filter.mpr ⟨mem_univ _,lt_of_not_ge (fun hz => he ⟨hl,hz⟩)⟩)
      · exact Or.inl (mem_filter.mpr ⟨mem_univ _,lt_of_not_ge hl⟩)
    have z5 := (card_le_card sub).trans (card_union_le X Y)
    have vv := (Nat.cast_le (α:=ℝ)).mpr z5
    rw [Nat.cast_add] at vv
    have cb := div_le_div_of_nonneg_right vv (show 0≤(2:ℝ)^n by positivity)
    rw [add_div] at cb
    change (X.card:ℝ)/_≤_ at L
    change (Y.card:ℝ)/_≤_ at A
    exact cb.trans (by linarith only [L,A,small])
  rw [sum_add_distrib]
  calc _ ≤ 4*(1/(n:ℝ)^2)+4*(1/(n:ℝ)^2) := add_le_add (h k (by omega)) (h (k+1) (by omega))
       _ ≤ 8*((log n)^7/(n:ℝ)^(3/2:ℝ)) := by linarith
       _ = _ := by ring

end Green92Typical

theorem OMA.solution : OMA.R_Green92_green_92_variants_chase_lower_R1_H1_R1.H1 := Green92Typical.typical
