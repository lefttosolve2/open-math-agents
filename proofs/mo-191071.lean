import OMAStatements.S_mo_191071
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_191071.main := by
  intro h
  obtain ⟨S, hne, hcl, hcard⟩ :=
    h ℕ Unit (fun _ => 1) (fun _ (x : Fin 1 → ℕ) => x 0 - 1) Cardinal.mk_nat
  have hinf : S.Infinite := Set.infinite_coe_iff.1 (Cardinal.infinite_iff.2 hcard.ge)
  apply hne
  ext n
  simp only [Set.mem_univ, iff_true]
  obtain ⟨m, hm, hnm⟩ := hinf.exists_gt n
  have key : ∀ j, m - j ∈ S := by
    intro j
    induction j with
    | zero => simpa using hm
    | succ j ih =>
      have h1 := hcl () (fun _ => m - j) (fun _ => ih)
      have h2 : m - (j + 1) = m - j - 1 := by omega
      rw [h2]
      exact h1
  have h3 := key (m - n)
  rwa [Nat.sub_sub_self hnm.le] at h3
