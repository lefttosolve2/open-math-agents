import OMAStatements.S_mo_385731
import Mathlib

open Filter

private def reverseBlock (n : ℕ) : ℕ := n.sqrt ^ 2 + (2 * n.sqrt - (n - n.sqrt ^ 2))

private theorem reverseBlock_bounds (n : ℕ) : n.sqrt ^ 2 ≤ reverseBlock n ∧ reverseBlock n < (n.sqrt+1)^2 := by
  have h2 := Nat.lt_succ_sqrt' n
  have hs := Nat.sqrt_le' n
  have h2' : n < n.sqrt ^ 2 + 2*n.sqrt + 1 := by nlinarith
  have hd : n - n.sqrt ^ 2 ≤ 2*n.sqrt := by omega
  have hupper : 2*n.sqrt - (n - n.sqrt ^ 2) ≤ 2*n.sqrt := Nat.sub_le _ _
  unfold reverseBlock
  constructor
  · omega
  · nlinarith

private theorem sqrt_reverseBlock (n : ℕ) : (reverseBlock n).sqrt = n.sqrt := by
  exact (Nat.eq_sqrt'.mpr (reverseBlock_bounds n)).symm

private theorem reverseBlock_reverseBlock (n : ℕ) : reverseBlock (reverseBlock n) = n := by
  have hs := Nat.sqrt_le' n
  have h2 := Nat.lt_succ_sqrt' n
  have h2' : n < n.sqrt ^ 2 + 2*n.sqrt + 1 := by nlinarith
  have hd : n - n.sqrt ^ 2 ≤ 2*n.sqrt := by omega
  change (reverseBlock n).sqrt ^ 2 + (2*(reverseBlock n).sqrt - (reverseBlock n-(reverseBlock n).sqrt^2)) = n
  rw [sqrt_reverseBlock]
  unfold reverseBlock
  omega

private def sigma : ℕ ≃ ℕ := ⟨reverseBlock, reverseBlock, reverseBlock_reverseBlock, reverseBlock_reverseBlock⟩

private theorem prefix_stable (q i : ℕ) (hi : i < q^2) : reverseBlock i < q^2 := by
  have hs : i.sqrt < q := Nat.sqrt_lt'.mpr hi
  have hs' : i.sqrt + 1 ≤ q := by omega
  exact lt_of_lt_of_le (reverseBlock_bounds i).2 (Nat.pow_le_pow_left hs' 2)

private theorem sum_prefix (a : ℕ → ℝ) (q : ℕ) :
    (∑ i ∈ Finset.range (q^2), a (sigma i)) = ∑ i ∈ Finset.range (q^2), a i := by
  classical
  apply Finset.sum_bij (fun i _ => reverseBlock i)
  · intro i hi
    exact Finset.mem_range.mpr (prefix_stable q i (Finset.mem_range.mp hi))
  · intro i hi j hj hij
    have hh := congrArg reverseBlock hij
    simpa [reverseBlock_reverseBlock] using hh
  · intro j hj
    refine ⟨reverseBlock j, Finset.mem_range.mpr (prefix_stable q j (Finset.mem_range.mp hj)), ?_⟩
    exact reverseBlock_reverseBlock j
  · intro i hi
    rfl

private theorem displacement (q : ℕ) :
    |((sigma (q^2) : ℤ) - (q^2 : ℕ))| = (2*q : ℕ) := by
  change |((reverseBlock (q^2) : ℤ) - (q^2 : ℕ))| = (2*q : ℕ)
  have hr : reverseBlock (q^2) = q^2 + 2*q := by simp [reverseBlock, Nat.sqrt_eq']
  rw [hr]
  push_cast
  have hnonneg : (0 : ℤ) ≤ (q : ℤ)^2 + 2*q - q^2 := by nlinarith [Int.natCast_nonneg q]
  rw [abs_of_nonneg hnonneg]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_385731.main) := by
  intro h
  have hdisp : Tendsto (fun q : ℕ => |((sigma (q^2) : ℤ) - (q^2 : ℕ))|) atTop atTop := by
    simp_rw [displacement]
    exact tendsto_atTop_mono (fun q => by exact_mod_cast (show q ≤ 2*q by omega))
      tendsto_natCast_atTop_atTop
  obtain ⟨a,L,L',hL,hL',hne⟩ := h sigma (fun q => q^2) hdisp
  have hsq : Tendsto (fun q : ℕ => q^2) atTop atTop := tendsto_pow_atTop (by decide)
  have hleft := hL.comp hsq
  have hright := hL'.comp hsq
  have heq : (fun q : ℕ => ∑ i ∈ Finset.range (q^2), a (sigma i)) =
      (fun q : ℕ => ∑ i ∈ Finset.range (q^2), a i) := funext (sum_prefix a)
  change Tendsto (fun q : ℕ => ∑ i ∈ Finset.range (q^2), a (sigma i)) atTop (nhds L') at hright
  rw [heq] at hright
  exact hne (tendsto_nhds_unique hleft hright)