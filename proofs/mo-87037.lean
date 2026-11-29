import OMAStatements.S_mo_87037
import Mathlib

namespace OMA.P87037

variable {p : ℕ} [Fact p.Prime]

def U (A : Finset (ZMod p)) (a : ℕ → ZMod p) (k : ℕ) : Finset (ZMod p) :=
  (Finset.range k).biUnion (fun j => A.image (fun y => y + a j))

def Exp (A : Finset (ZMod p)) (a : ℕ → ZMod p) (k : ℕ) : Prop :=
  ∀ i < k, ∃ x ∈ A, ∀ j < i, x + a i ∉ A.image (fun y => y + a j)

lemma mem_U {A : Finset (ZMod p)} {a : ℕ → ZMod p} {k : ℕ} {z : ZMod p} :
    z ∈ U A a k ↔ ∃ j < k, z ∈ A.image (fun y => y + a j) := by
  unfold U
  simp only [Finset.mem_biUnion, Finset.mem_range]

lemma exists_full (A : Finset (ZMod p)) (hA : A.Nonempty) :
    ∀ n : ℕ, ∀ (k : ℕ) (a : ℕ → ZMod p), Exp A a k → Fintype.card (ZMod p) - (U A a k).card = n →
      ∃ (k' : ℕ) (a' : ℕ → ZMod p), Exp A a' k' ∧ U A a' k' = Finset.univ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k a hE hn
    by_cases hU : U A a k = Finset.univ
    · exact ⟨k, a, hE, hU⟩
    · obtain ⟨u, hu⟩ : ∃ u, u ∉ U A a k := by
        by_contra h
        push_neg at h
        exact hU (Finset.eq_univ_iff_forall.mpr h)
      obtain ⟨x0, hx0⟩ := hA
      let a' : ℕ → ZMod p := fun i => if i < k then a i else u - x0
      have ha' : ∀ j < k, a' j = a j := fun j hj => by simp [a', hj]
      have hak : a' k = u - x0 := by simp [a']
      have hE' : Exp A a' (k + 1) := by
        intro i hi
        by_cases hik : i < k
        · obtain ⟨x, hx, hxj⟩ := hE i hik
          refine ⟨x, hx, fun j hj => ?_⟩
          have hjk : j < k := lt_trans hj hik
          rw [ha' i hik, ha' j hjk]
          exact hxj j hj
        · have hi' : i = k := by omega
          refine ⟨x0, hx0, fun j hj => ?_⟩
          intro hmem
          apply hu
          rw [mem_U]
          refine ⟨j, by omega, ?_⟩
          have e : x0 + a' i = u := by rw [hi', hak]; ring
          have hjk : j < k := by omega
          rw [ha' j hjk] at hmem
          rwa [e] at hmem
      have hsub : insert u (U A a k) ⊆ U A a' (k + 1) := by
        intro z hz
        rw [Finset.mem_insert] at hz
        rw [mem_U]
        rcases hz with rfl | hz
        · refine ⟨k, by omega, ?_⟩
          rw [Finset.mem_image]
          exact ⟨x0, hx0, by rw [hak]; ring⟩
        · rw [mem_U] at hz
          obtain ⟨j, hj, hz⟩ := hz
          exact ⟨j, by omega, by rwa [ha' j hj]⟩
      have hcard : (U A a k).card + 1 ≤ (U A a' (k + 1)).card := by
        have := Finset.card_le_card hsub
        rwa [Finset.card_insert_of_notMem hu] at this
      have hle : (U A a' (k + 1)).card ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
      exact ih (Fintype.card (ZMod p) - (U A a' (k + 1)).card) (by omega) (k + 1) a' hE' rfl

end OMA.P87037

open OMA.P87037 in
theorem OMA.solution : type_of% @OMA.S_mo_87037.main := by
  intro p _ A hA
  obtain ⟨k, a, hE, hU⟩ := exists_full A hA _ 0 (fun _ => 1) (by intro i hi; omega) rfl
  refine ⟨k, a, ?_, hE⟩
  have h1 : (U A a k).card ≤ ∑ j ∈ Finset.range k, (A.image (fun y => y + a j)).card :=
    Finset.card_biUnion_le
  have h2 : ∑ j ∈ Finset.range k, (A.image (fun y => y + a j)).card ≤ ∑ j ∈ Finset.range k, A.card :=
    Finset.sum_le_sum (fun j _ => Finset.card_image_le)
  rw [hU, Finset.card_univ, ZMod.card] at h1
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h2
  exact h1.trans h2
