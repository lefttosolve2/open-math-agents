import OMAStatements.S_arxiv_2004_12605
import Mathlib

theorem OMA.aux_comm {G : Type*} [Group G] (x y : G)
    (hc : Commute (x⁻¹ * y⁻¹ * x * y) y) (n : ℕ) :
    x⁻¹ * (y ^ n)⁻¹ * x * y ^ n = (x⁻¹ * y⁻¹ * x * y) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : x⁻¹ * (y ^ (n+1))⁻¹ * x * y ^ (n+1)
        = (x⁻¹ * y⁻¹ * x * y) * y⁻¹ * (x⁻¹ * (y ^ n)⁻¹ * x * y ^ n) * y := by
      rw [pow_succ, mul_inv_rev]; group
    rw [h1, ih]
    have h2 : Commute ((x⁻¹ * y⁻¹ * x * y) ^ n) y := hc.pow_left n
    rw [mul_assoc (_ * y⁻¹), h2.eq, pow_succ']
    group

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_12605.main := by
  intro G _ p _ x y z t conjugates hc
  have hz : z = x⁻¹ * y⁻¹ * x * y := rfl
  have hL : conjugates = z ^ p := by
    show ((List.range p).map fun i => (y ^ i)⁻¹ * z * y ^ i).prod = z ^ p
    have hf : (fun i : ℕ => (y ^ i)⁻¹ * z * y ^ i) = fun _ => z := by
      funext i
      rw [mul_assoc, (hc.pow_right i).eq, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [hf, List.map_const', List.prod_replicate, List.length_range]
  refine ⟨?_, hL⟩
  rw [hL]
  show x⁻¹ * (y ^ p)⁻¹ * x * y ^ p = z ^ p
  rw [hz]
  exact OMA.aux_comm x y hc p
