import OMAReductions.R_oeis_a182580_R2

-- Credit: @para1lel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/30cb6cf7394e05c361e2359134eb48e4cdd853d8/reductions/oeis-a182580.R2.lean (Lucas square identity)

namespace OMA.R_oeis_a182580_R2_H1_R1

open Nat

private def lucas (k : ℕ) : ℕ := fib (2*k+2) + fib (2*k)

private theorem lucas_square (k : ℕ) :
    lucas k ^ 2 + 2 = fib (4*k+3) + fib (4*k+1) := by
  have h := Int.fib_succ_mul_fib_pred_sub_fib_sq ((2*k+1 : ℕ) : ℤ)
  rw [Int.natAbs_natCast] at h
  have hp : (-1 : ℤ)^(2*k+1) = -1 := by rw [pow_succ,pow_mul]; norm_num
  rw [hp, show ((2*k+1 : ℕ) : ℤ) + 1 = ((2*k+2 : ℕ) : ℤ) by push_cast; ring,
    show ((2*k+1 : ℕ) : ℤ) - 1 = ((2*k : ℕ) : ℤ) by push_cast; ring] at h
  simp only [Int.fib_natCast] at h
  rw [show 4*k+3=2*(2*k+1)+1 by omega, fib_two_mul_add_one (2*k+1),
    show 4*k+1=2*(2*k)+1 by omega, fib_two_mul_add_one (2*k),
    show 2*k+1+1=2*k+2 by omega]
  unfold lucas
  apply Int.ofNat_inj.mp
  push_cast
  nlinarith only [h]

private theorem fib_lucas_balance (k : ℕ) :
    fib (4*k+4) = lucas k ^ 2 + fib (4*k) + 2 := by
  have h2 : fib (4*k+2) = fib (4*k) + fib (4*k+1) := fib_add_two
  have h4 : fib (4*k+4) = fib (4*k+2) + fib (4*k+3) := by
    simpa only [show 4*k+2+1 = 4*k+3 by omega, show 4*k+2+2 = 4*k+4 by omega]
      using (@fib_add_two (4*k+2))
  rw [h4, h2]
  have h := lucas_square k
  omega

private def completion (k x y z : ℕ) : ℕ :=
  fib (4*k+4) - 1 - fib (2*z+2) - fib (2*x) - fib (2*y+1)

private theorem top_cutpoint {k x y z t : ℕ} (hk : 12 < k) (hxy : x ≤ y) (hyz : y ≤ z)
    (hz : z ≤ 2*k) (ht : t < lucas k)
    (he : t^2 + 1 + (fib (2*x) + fib (2*y+1) + fib (2*z+2)) = fib (4*k+4)) :
    z = 2*k-1 ∨ z = 2*k := by
  by_contra! h
  have hx : fib (2*x) ≤ fib (4*k-4) := fib_mono (by omega)
  have hy : fib (2*y+1) ≤ fib (4*k-3) := fib_mono (by omega)
  have hz' : fib (2*z+2) ≤ fib (4*k-2) := fib_mono (by omega)
  have hf : fib (4*k-2) = fib (4*k-4) + fib (4*k-3) := by
    simpa only [show 4*k-4+1 = 4*k-3 by omega, show 4*k-4+2 = 4*k-2 by omega]
      using (@fib_add_two (4*k-4))
  have hg : fib (4*k) = fib (4*k-2) + fib (4*k-1) := by
    simpa only [show 4*k-2+1 = 4*k-1 by omega, show 4*k-2+2 = 4*k by omega]
      using (@fib_add_two (4*k-2))
  have hm : fib (4*k-2) ≤ fib (4*k-1) := fib_mono (by omega)
  have hsq := Nat.pow_le_pow_left (Nat.le_of_lt ht) 2
  have hb := fib_lucas_balance k
  omega

private def squareResidues (n : ℕ) : Bool :=
  (0x202021202030213 : ℕ).testBit (n % 64) &&
    (0x402483012450293 : ℕ).testBit (n % 63) &&
    (0x1218a019866014613 : ℕ).testBit (n % 65)

private theorem squareResidues_square (t : ℕ) : squareResidues (t^2) = true := by
  have h64 : ∀ r : Fin 64, (0x202021202030213 : ℕ).testBit ((r.val*r.val) % 64) = true := by
    decide +kernel
  have h63 : ∀ r : Fin 63, (0x402483012450293 : ℕ).testBit ((r.val*r.val) % 63) = true := by
    decide +kernel
  have h65 : ∀ r : Fin 65, (0x1218a019866014613 : ℕ).testBit ((r.val*r.val) % 65) = true := by
    decide +kernel
  simp only [squareResidues, Bool.and_eq_true, pow_two]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Nat.mul_mod t t 64]
    exact h64 ⟨t % 64, Nat.mod_lt _ (by decide)⟩
  · rw [Nat.mul_mod t t 63]
    exact h63 ⟨t % 63, Nat.mod_lt _ (by decide)⟩
  · rw [Nat.mul_mod t t 65]
    exact h65 ⟨t % 65, Nat.mod_lt _ (by decide)⟩

private def excludesSmallSquare (bound n : ℕ) : Bool :=
  if squareResidues n then
    let r := n.sqrt
    decide (r^2 ≠ n ∨ bound ≤ r)
  else true

private theorem excludesSmallSquare_sound {bound t : ℕ} (h : excludesSmallSquare bound (t^2) = true) :
    bound ≤ t := by
  simpa [excludesSmallSquare, squareResidues_square, Nat.sqrt_eq'] using h

private def terms (z shift : ℕ) : List (ℕ × ℕ) :=
  (List.range (z+1)).map fun j => (j, fastFib (2*j+shift))

private theorem term_mem_drop {z shift r j : ℕ} (hr : r ≤ j) (hj : j ≤ z) :
    (j, fib (2*j+shift)) ∈ (terms z shift).drop r := by
  apply List.mem_drop_iff_getElem.mpr
  refine ⟨j-r, by simp [terms]; omega, ?_⟩
  simp [terms, fastFib_eq, show r+(j-r) = j by omega]

private def checkCutpoint (k z : ℕ) : Bool :=
  let bound := fastFib (2*k+2) + fastFib (2*k)
  let target := fastFib (4*k+4) - 1 - fastFib (2*z+2)
  let right := terms z 1
  (terms z 0).all fun (x, a) =>
    (right.drop x).all fun (_, b) => excludesSmallSquare bound (target - a - b)

private theorem checkCutpoint_sound {k z x y t : ℕ} (h : checkCutpoint k z = true)
    (hxy : x ≤ y) (hyz : y ≤ z) (he : completion k x y z = t^2) : lucas k ≤ t := by
  have hx : (x, fib (2*x)) ∈ terms z 0 := by
    simpa using (term_mem_drop (z := z) (shift := 0) (r := 0) (j := x) (by omega) (by omega))
  have hy := term_mem_drop (shift := 1) hxy hyz
  unfold checkCutpoint at h
  have hr := List.all_eq_true.mp h (x, fib (2*x)) hx
  have hc := List.all_eq_true.mp hr (y, fib (2*y+1)) hy
  have hc' : excludesSmallSquare (lucas k) (completion k x y z) = true := by
    simpa [lucas, completion, fastFib_eq] using hc
  rw [he] at hc'
  exact excludesSmallSquare_sound hc'

private def checkOrder (k : ℕ) : Bool := checkCutpoint k (2*k-1) && checkCutpoint k (2*k)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem orders_checked {k : ℕ} (hk : 13 ≤ k) (hk' : k ≤ 56) : checkOrder k = true := by
  interval_cases k <;> decide +kernel

private def Exclusion (k z : ℕ) : Prop :=
  ∀ x y : ℕ, x ≤ y → y ≤ z → squareResidues (completion k x y z) = true →
    ∀ t < lucas k, completion k x y z ≠ t^2

/-- Exclude the remaining square completions with largest cutpoint `2*k-1`. -/
def H1 : Prop := ∀ k : ℕ, 56 < k → Exclusion k (2*k-1)

/-- Exclude the remaining square completions with largest cutpoint `2*k`. -/
def H2 : Prop := ∀ k : ℕ, 56 < k → Exclusion k (2*k)

theorem main : H1 → H2 → OMA.R_oeis_a182580_R2.H1 := by
  intro h1 h2 k hk c hc t ht he
  let x : ℕ := c 0
  let y : ℕ := c 1
  let z : ℕ := c 2
  have hxy : x ≤ y := hc (by decide : (0 : Fin 3) ≤ 1)
  have hyz : y ≤ z := hc (by decide : (1 : Fin 3) ≤ 2)
  have hz : z ≤ 2*k := Nat.le_of_lt_succ (c 2).isLt
  have he' : t^2 + 1 + (fib (2*x) + fib (2*y+1) + fib (2*z+2)) = fib (4*k+4) := by
    simpa [x, y, z, Fin.sum_univ_three] using he
  have hcplt : completion k x y z = t^2 := by unfold completion; omega
  have hm : squareResidues (completion k x y z) = true := by
    rw [hcplt, squareResidues_square]
  have htop := top_cutpoint hk hxy hyz hz ht he'
  by_cases h56 : k ≤ 56
  · have ho := orders_checked (by omega) h56
    simp only [checkOrder, Bool.and_eq_true] at ho
    have hz' : checkCutpoint k z = true := by
      rcases htop with e | e
      · rw [e]; exact ho.1
      · rw [e]; exact ho.2
    exact (Nat.not_le_of_lt ht) (checkCutpoint_sound hz' hxy hyz hcplt)
  · rcases htop with h | h
    · exact h1 k (by omega) x y hxy (h ▸ hyz) (h ▸ hm) t ht (h ▸ hcplt)
    · exact h2 k (by omega) x y hxy (h ▸ hyz) (h ▸ hm) t ht (h ▸ hcplt)

end OMA.R_oeis_a182580_R2_H1_R1
