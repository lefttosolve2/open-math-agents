import OMAStatements.S_mo_218464
import Mathlib

namespace OMA.H218

open Topology

local instance : Add (Ultrafilter ℕ+) := Ultrafilter.add

open Classical in
noncomputable def G (p : Ultrafilter ℕ+) (y : ℕ → Bool) : ℕ → Bool :=
  fun j => decide ({k : ℕ+ | y ((k : ℕ) + j) = true} ∈ p)

lemma G_add (p q : Ultrafilter ℕ+) (y : ℕ → Bool) : G (p + q) y = G p (G q y) := by
  funext j
  classical
  unfold G
  apply Bool.decide_congr
  rw [← Ultrafilter.mem_coe]
  change (∀ᶠ k : ℕ+ in ((p + q : Ultrafilter ℕ+) : Filter ℕ+), y ((k : ℕ) + j) = true) ↔ _
  rw [Ultrafilter.eventually_add]
  change (∀ᶠ a : ℕ+ in (p : Filter ℕ+), ∀ᶠ b : ℕ+ in (q : Filter ℕ+), y (((a + b : ℕ+) : ℕ) + j) = true) ↔
    (∀ᶠ a : ℕ+ in (p : Filter ℕ+), G q y ((a : ℕ) + j) = true)
  apply Filter.eventually_congr
  filter_upwards with a
  unfold G
  rw [decide_eq_true_iff]
  change (∀ᶠ b : ℕ+ in (q : Filter ℕ+), _) ↔ (∀ᶠ b : ℕ+ in (q : Filter ℕ+), _)
  apply Filter.eventually_congr
  filter_upwards with b
  rw [PNat.add_coe]
  ring_nf

open Classical in
lemma cont_mem (S : Set ℕ+) : Continuous (fun p : Ultrafilter ℕ+ => decide (S ∈ p)) := by
  rw [continuous_discrete_rng]
  intro b
  cases b
  · have : (fun p : Ultrafilter ℕ+ => decide (S ∈ p)) ⁻¹' {false} = {p | Sᶜ ∈ p} := by
      ext p
      simp [Ultrafilter.compl_mem_iff_notMem]
    rw [this]
    exact ultrafilter_isOpen_basic _
  · have : (fun p : Ultrafilter ℕ+ => decide (S ∈ p)) ⁻¹' {true} = {p | S ∈ p} := by
      ext p
      simp
    rw [this]
    exact ultrafilter_isOpen_basic _

lemma cont_G (y : ℕ → Bool) : Continuous (fun p => G p y) := by
  apply continuous_pi
  intro j
  exact cont_mem {k : ℕ+ | y ((k : ℕ) + j) = true}

lemma G_inj : Function.Injective G := by
  intro p q h
  apply Ultrafilter.ext
  intro A
  classical
  have := congrFun (congrFun h (fun n => decide (∃ a ∈ A, (a : ℕ) = n))) 0
  simp only [G, add_zero, decide_eq_decide] at this
  have e : ∀ r : Ultrafilter ℕ+, ({k : ℕ+ | decide (∃ a ∈ A, (a : ℕ) = (k : ℕ)) = true} ∈ r) ↔ A ∈ r := by
    intro r
    have : {k : ℕ+ | decide (∃ a ∈ A, (a : ℕ) = (k : ℕ)) = true} = A := by
      ext k
      simp [PNat.coe_inj]
    rw [this]
  rw [e, e] at this
  exact this

end OMA.H218

open OMA.H218 in
theorem OMA.solution : type_of% @OMA.S_mo_218464.main := by
  let e := cantorSetHomeomorphNatToBool
  refine ⟨fun p x => e.symm (G p (e x)), ?_, ?_⟩
  · have hc : Continuous (fun p : Ultrafilter ℕ+ => fun x : cantorSet => e.symm (G p (e x))) := by
      apply continuous_pi
      intro x
      exact e.symm.continuous.comp (cont_G (e x))
    have hi : Function.Injective (fun p : Ultrafilter ℕ+ => fun x : cantorSet => e.symm (G p (e x))) := by
      intro p q h
      apply G_inj
      funext y
      have := congrFun h (e.symm y)
      simpa using this
    exact (hc.isClosedEmbedding hi).isEmbedding
  · intro p q
    funext x
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
    rw [G_add]
