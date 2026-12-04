import OMAStatements.S_arxiv_1911_09172
import Mathlib

open OMA.S_arxiv_1911_09172 Function

private def e {n : ℕ} : Equiv.Perm (ZMod n × ZMod n) where
  toFun := rotationMap
  invFun := fun p => (p.1 + p.2, p.1)
  left_inv := by rintro ⟨a,b⟩; simp [rotationMap]
  right_inv := by rintro ⟨a,b⟩; simp [rotationMap]

private lemma orbit {n : ℕ} (a : ZMod n) (j : ℕ) :
    ((@e n).symm : _ → _)^[j+1] (0,a) = ((Nat.fib (j+1) : ZMod n)*a, (Nat.fib j : ZMod n)*a) := by
  induction j with
  | zero => simp [e]
  | succ j ih =>
    rw [iterate_succ_apply', ih, Nat.fib_add_two]
    simp [e, add_mul, add_comm]

private lemma invperiod {α : Type*} (f : Equiv.Perm α) (k : ℕ) (p : α) : IsPeriodicPt f k p ↔ IsPeriodicPt f.symm k p := by
  change (⇑f)^[k] p = p ↔ (⇑(f⁻¹))^[k] p = p
  rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow, inv_pow, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
  exact eq_comm

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_09172.main := by
  intro m n hn
  have : NeZero n := ⟨hn.ne'⟩
  change (∃ k > 0, IsPeriodicPt (@e n) k (0, (m : ZMod n))) ∧ _
  constructor
  · refine ⟨orderOf (@e n), orderOf_pos _, ?_⟩
    change (⇑(@e n))^[orderOf (@e n)] _ = _
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]; rfl
  · intro hc k
    change IsPeriodicPt (@e n) k _ ↔ _
    rw [invperiod]
    have hu := (ZMod.isUnit_iff_coprime m n).2 hc
    constructor
    · intro h j
      change (⇑(@e n).symm)^[k] (0,↑m) = (0,↑m) at h
      have hh := congrArg ((⇑(@e n).symm)^[j+1]) h
      rw [← iterate_add_apply, show j+1+k = (j+k)+1 by omega, orbit, orbit] at hh
      exact hu.mul_right_cancel (congrArg Prod.snd hh)
    · intro h
      apply (@e n).symm.injective
      change (⇑(@e n).symm) ((⇑(@e n).symm)^[k] _) = _
      rw [← iterate_succ_apply' (⇑(@e n).symm) k]
      rw [orbit]
      have h₀ := h 0
      have h₁ := h 1
      apply Prod.ext
      · simpa [Nat.add_comm 1 k, e] using congrArg (fun x : ZMod n => x * m) h₁
      · simpa [e] using congrArg (fun x : ZMod n => x * m) h₀
