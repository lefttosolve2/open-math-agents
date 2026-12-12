import OMAStatements.S_mo_176680
import Mathlib.Tactic

open OMA.S_mo_176680 Finset
open scoped BigOperators
open scoped Classical

private noncomputable def weight (k : ℕ) (E : Edges) (a x : ℕ) : ℕ :=
  if E a x then max 1 (k - 1) else max 1 k

private noncomputable def bound (k : ℕ) (S : Finset ℕ) (E : Edges) (a : ℕ) : ℕ :=
  ∏ x ∈ S.erase a, weight k E a x

private theorem weight_pos (k : ℕ) (E : Edges) (a x : ℕ) : 1 ≤ weight k E a x := by
  classical
  unfold weight
  split <;> omega

private theorem weight_le (k : ℕ) (E : Edges) (a x : ℕ) : weight k E a x ≤ max 1 k := by
  classical
  unfold weight
  split <;> omega

private theorem weight_mono (k : ℕ) (E F : Edges) (a x : ℕ) (h : E a x → F a x) :
    weight k F a x ≤ weight k E a x := by
  classical
  unfold weight
  by_cases he : E a x
  · simp [he, h he]
  · by_cases hf : F a x
    · simp only [he, hf, if_true, if_false]
      omega
    · simp [he, hf]

private theorem bound_le (k : ℕ) (S : Finset ℕ) (E : Edges) (a : ℕ) :
    bound k S E a ≤ max 1 k ^ (S.erase a).card := by
  unfold bound
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod' (fun x _ => weight_le k E a x)

private theorem contract_bound (k : ℕ) (S : Finset ℕ) (E : Edges) (a u v : ℕ) :
    bound k (S.erase v) (contract E u v) a ≤
      ∏ x ∈ (S.erase a).erase v, weight k E a x := by
  unfold bound
  have herase : (S.erase v).erase a = (S.erase a).erase v := by
    ext x
    simp only [Finset.mem_erase, and_left_comm]
  rw [herase]
  exact Finset.prod_le_prod' (fun x _ => weight_mono k E (contract E u v) a x Or.inl)

private theorem trace_bound {k : ℕ} {S : Finset ℕ} {E : Edges} {a leaves : ℕ}
    (trace : Trace k S E a leaves) : leaves ≤ bound k S E a := by
  classical
  induction trace with
  | @stop k S E a =>
    exact Finset.one_le_prod' (fun x _ => weight_pos k E a x)
  | @force k S E a u v leaves keep remove order preserve child ih =>
    have hsub : (S.erase a).erase v ⊆ S.erase a := Finset.erase_subset _ _
    have hprod := Finset.prod_le_prod_of_subset_of_one_le' hsub
      (f := weight k E a) (fun x _ _ => weight_pos k E a x)
    exact ih.trans ((contract_bound k S E a u v).trans hprod)
  | @advance k S E a b leaves budget universal child ih =>
    have hcard : ((S.erase a).erase b).card ≤ (S.erase a).card :=
      Finset.card_le_card (Finset.erase_subset _ _)
    have hone : 0 < max 1 (k - 1) := by omega
    have huniv : bound k S E a = max 1 (k - 1) ^ (S.erase a).card := by
      unfold bound
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl (fun x hx => by simp [weight, universal x hx])
    rw [huniv]
    exact ih.trans ((bound_le (k - 1) (S.erase a) E b).trans
      (Nat.pow_le_pow_right hone hcard))
  | @split k S E a v left right budget other nonedge added merged ihAdded ihMerged =>
    let tail := ∏ x ∈ (S.erase a).erase v, weight k E a x
    have hjoin : bound k (S.erase v) (contract E a v) a ≤ tail :=
      contract_bound k S E a a v
    have haddTail :
        (∏ x ∈ (S.erase a).erase v, weight k (addEdge E a v) a x) ≤ tail :=
      Finset.prod_le_prod' (fun x _ => weight_mono k E (addEdge E a v) a x Or.inl)
    have hvAdded : weight k (addEdge E a v) a v = k - 1 := by
      have h : addEdge E a v a v := Or.inr (Or.inl ⟨rfl, rfl⟩)
      simp [weight, h, show 1 ≤ k - 1 by omega]
    have hvOriginal : weight k E a v = k := by
      simp [weight, nonedge, show 1 ≤ k by omega]
    have hadd : bound k S (addEdge E a v) a ≤ tail * (k - 1) := by
      unfold bound
      rw [← Finset.prod_erase_mul _ _ other, hvAdded]
      exact Nat.mul_le_mul_right _ haddTail
    have horiginal : bound k S E a = tail * k := by
      unfold bound
      rw [← Finset.prod_erase_mul _ _ other, hvOriginal]
    calc
      left + right ≤ tail * (k - 1) + tail :=
        Nat.add_le_add (ihAdded.trans hadd) (ihMerged.trans hjoin)
      _ = tail * k := by
        have hs : (k - 1).succ = k := by omega
        rw [← Nat.mul_succ, hs]
      _ = bound k S E a := horiginal.symm

theorem OMA.solution : type_of% @OMA.S_mo_176680.main := by
  intro S E pivot leaves trace
  exact (trace_bound trace).trans (bound_le 3 S E pivot)
