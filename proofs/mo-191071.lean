import OMAStatements.S_mo_191071
import Mathlib

/-!
On the natural numbers take the single unary operation `n ↦ n - 1`. A subalgebra of size aleph zero
is infinite, hence unbounded, and it is closed under predecessors, so it contains every natural
number: there is no proper subalgebra of full size.
-/

theorem OMA.solution : type_of% @OMA.S_mo_191071.main := by
  intro h
  obtain ⟨S, hne, hcl, hcard⟩ := h ℕ Unit (fun _ => 1) (fun _ x => x 0 - 1) Cardinal.mk_nat
  apply hne
  have hinf : S.Infinite := Set.infinite_coe_iff.mp (Cardinal.aleph0_le_mk_iff.mp hcard.ge)
  have hdown : ∀ m ∈ S, ∀ k : ℕ, m - k ∈ S := by
    intro m hm k
    induction k with
    | zero => exact hm
    | succ k ih =>
      have hk := hcl () (fun _ => m - k) (fun _ => ih)
      have e : m - (k + 1) = m - k - 1 := by omega
      rw [e]
      exact hk
  refine Set.eq_univ_of_forall fun n => ?_
  obtain ⟨m, hm, hnm⟩ := hinf.exists_gt n
  have hmem := hdown m hm (m - n)
  have e : m - (m - n) = n := by omega
  rwa [e] at hmem
