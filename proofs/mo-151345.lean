import OMAStatements.S_mo_151345
import Mathlib

open OMA.S_mo_151345 Polynomial
theorem OMA.solution : type_of% @OMA.S_mo_151345.main := by
  intro ι _ U w h
  have poly (p : ℂ[X]) : stable U (fun i => p.eval (w i:ℂ)) := by
    intro x hx
    induction p using Polynomial.induction_on with
    | C a => simpa [Pi.smul_def] using U.smul_mem a hx
    | add p q hp hq =>
      simpa only [eval_add,add_mul,Pi.add_def] using U.add_mem hp hq
    | monomial n a ih =>
      have k := h _ ih
      convert k using 1
      funext i
      simp only [eval_mul,eval_C,eval_pow,eval_X,pow_succ]
      ring
  have every (f : ℤ → ℂ) : stable U (fun i => f (w i)) := by
    let s := Finset.univ.image w
    let p := Lagrange.interpolate s (fun a : ℤ => (a:ℂ)) f
    have eq (i : ι) : p.eval (w i:ℂ) = f (w i) :=
      Lagrange.eval_interpolate_at_node f Int.cast_injective.injOn
        (Finset.mem_image_of_mem w (Finset.mem_univ i))
    simpa only [eq] using poly p
  refine ⟨fun t _ => every (fun a => t^a),?_⟩
  intro a x hx
  simpa only [ite_mul,one_mul,zero_mul] using
    every (fun j => if j=a then 1 else 0) x hx
