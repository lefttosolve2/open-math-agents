import OMAReductions.R_arxiv_1804_07104_R1_H2_R1
import Mathlib

private def L (n t k : ℕ) : ℕ :=
  if k % 2 = 0 then k else if k/2 ≤ t then 2*(t-k/2)+1 else 2*(n+t-k/2)+1

private theorem R {m : ℕ} (k : Fin m) :
    (finRotate m k).val = if k.val+1 = m then 0 else k.val+1 := by
  cases m with
  | zero => exact Fin.elim0 k
  | succ m =>
    rw [coe_finRotate]; split <;> split <;> first | rfl | (exfalso; apply_assumption; apply Fin.ext; simp_all [Fin.last]) | (subst_vars; simp_all [Fin.last])

theorem OMA.solution : OMA.R_arxiv_1804_07104_R1_H2_R1.H1 := by
  intro n t ht p q r s
  let f (k : Fin (2*n)) : Fin (2*n) := ⟨L n t k.val, by
    have := k.isLt
    unfold L; split <;> (try split) <;> omega⟩
  have hinj : Function.Injective f := by
    intro i j h
    have h' : L n t i.val = L n t j.val := congrArg Fin.val h
    have := i.isLt; have := j.isLt
    apply Fin.ext
    unfold L at h'; split at h' <;> (repeat' split at h') <;> omega
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), fun k => ?_⟩
  change Nat.Prime (L n t k.val + 1 + (L n t (finRotate (2*n) k).val + 1))
  have := k.isLt
  rw [R]; unfold L
  split <;> (repeat' split) <;> first | convert p using 1 <;> omega | convert q using 1 <;> omega | convert r using 1 <;> omega | convert s using 1 <;> omega | omega
