import OMAStatements.S_mo_391226
import Mathlib
open MeasureTheory OMA.S_mo_391226

theorem OMA.solution : type_of% @OMA.S_mo_391226.main := by
  intro n hn μ hμ Y hY horth parseval f hf j
  let a := coefficient μ Y f
  let G := fun l => coefficient μ Y (prodY Y l) j
  let M := fun (k : ℕ) (l : List ℕ) => ∫ x, f x ^ k * prodY Y l x * Y j x ∂μ
  have step (k : ℕ) (l : List ℕ) : HasSum (fun i => a i * M k (i :: l)) (M (k+1) l) := by
    let v : C(Sphere n, ℝ) := f ^ k * prodY Y l * Y j
    have h := parseval f v
    have hi (i : ℕ) : coefficient μ Y v i = M k (i :: l) := by
      unfold coefficient M
      apply integral_congr_ae
      filter_upwards with x
      simp [v, prodY, mul_assoc, mul_comm, mul_left_comm]
    have he : (∫ x, f x * v x ∂μ) = M (k+1) l := by
      unfold M
      apply integral_congr_ae
      filter_upwards with x
      simp [v, pow_succ, mul_assoc, mul_left_comm, mul_comm]
    simpa only [hi, he, a] using h
  have eqM (k : ℕ) : ∀ l, contract a G k l = M k l := by
    induction k with
    | zero => intro l; simp [contract, M, G, coefficient]
    | succ k ih => intro l; simpa only [contract, ih] using (step k l).tsum_eq
  change coefficient μ Y (fun x => f x ^ n) j = contract a G n [] ∧ _
  constructor
  · rw [eqM]; simp [M, coefficient, prodY]
  · intro k hk l
    change HasSum (fun i => a i * contract a G k (i :: l)) (contract a G (k+1) l)
    simpa only [eqM] using step k l
