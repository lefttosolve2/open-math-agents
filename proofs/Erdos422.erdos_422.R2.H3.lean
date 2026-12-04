import OMAReductions.R_Erdos422_erdos_422_R2
import Mathlib

-- Credit: @wqty123

lemma infinite_of_seed_step_direct {α : Type*} [Preorder α] (s : Set α) (h0 : ∃ x : α, x ∈ s)
    (hstep : ∀ x : α, x ∈ s → ∃ y : α, y ∈ s ∧ x < y) : s.Infinite := by
  classical
  obtain ⟨x0, hx0⟩ := h0
  let next : {x : α // x ∈ s} → {x : α // x ∈ s} := fun x =>
    ⟨Classical.choose (hstep x.1 x.2), (Classical.choose_spec (hstep x.1 x.2)).1⟩
  have hnext (x : {x : α // x ∈ s}) : x.1 < (next x).1 :=
    (Classical.choose_spec (hstep x.1 x.2)).2
  let start : {x : α // x ∈ s} := ⟨x0, hx0⟩
  let seqv : ℕ → {x : α // x ∈ s} := fun n => Nat.rec start (fun _ y => next y) n
  have hmono : StrictMono fun n => (seqv n).1 := by
    apply strictMono_nat_of_lt_succ
    intro n
    change (seqv n).1 < (next (seqv n)).1
    exact hnext (seqv n)
  exact Set.infinite_of_injective_forall_mem hmono.injective (fun n => (seqv n).2)

theorem OMA.solution : OMA.R_Erdos422_erdos_422_R2.H3 := by
  intro h1 h2 f hf
  exact infinite_of_seed_step_direct _ (h1 f hf) (h2 f hf)
