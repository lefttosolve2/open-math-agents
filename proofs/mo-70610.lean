import OMAStatements.S_mo_70610
import Mathlib

-- Problem: mo-70610
-- Upstream: https://mathoverflow.net/questions/70610
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux70610
open OMA.S_mo_70610

theorem ipc {n k : ℕ} (h : Fin k → Fin n) (j : Fin n) (C : ℝ) :
    ip (bucketVec h) (coord j C) = (if j ∈ Finset.image h Finset.univ then 1 else -1) * C := by
  unfold ip coord bucketVec
  simp [mul_ite, Finset.sum_ite_eq']

theorem pigeon {n k : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι] (H : ι → Fin k → Fin n) :
    ∃ j : Fin n, (Finset.univ.filter (fun i => j ∈ Finset.image (H i) Finset.univ)).card * n ≤
      Fintype.card ι * k := by
  classical
  have hsum : ∑ j : Fin n, (Finset.univ.filter (fun i => j ∈ Finset.image (H i) Finset.univ)).card
      ≤ Fintype.card ι * k := by
    calc ∑ j : Fin n, (Finset.univ.filter (fun i => j ∈ Finset.image (H i) Finset.univ)).card
        = ∑ j : Fin n, ∑ i : ι, (if j ∈ Finset.image (H i) Finset.univ then 1 else 0) := by
          apply Finset.sum_congr rfl; intro j _; rw [Finset.card_filter]
      _ = ∑ i : ι, ∑ j : Fin n, (if j ∈ Finset.image (H i) Finset.univ then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ i : ι, (Finset.image (H i) Finset.univ).card := by
          apply Finset.sum_congr rfl; intro i _
          rw [← Finset.card_filter]; congr 1; ext x; simp
      _ ≤ ∑ _i : ι, k := by
          apply Finset.sum_le_sum; intro i _
          calc (Finset.image (H i) Finset.univ).card ≤ (Finset.univ : Finset (Fin k)).card :=
                Finset.card_image_le
            _ = k := by simp
      _ = Fintype.card ι * k := by simp
  by_contra hc
  push Not at hc
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have h := Finset.sum_lt_sum_of_nonempty hne (fun j _ => hc j)
  rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  rw [← Finset.sum_mul] at h
  have h2 := Nat.mul_le_mul_right n hsum
  nlinarith

end OMA.Aux70610

open OMA.S_mo_70610 in
theorem OMA.solution : type_of% @OMA.S_mo_70610.main := by
  classical
  intro n k hkn ι _ _ H
  have hn : 0 < n := by omega
  obtain ⟨j, hj⟩ := OMA.Aux70610.pigeon hn H
  refine ⟨j, fun C hC => ?_⟩
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hval : ∀ i, ip (bucketVec (H i)) (coord j C) =
      (if j ∈ Finset.image (H i) Finset.univ then 1 else -1) * C := fun i => OMA.Aux70610.ipc _ _ _
  have hge : ∀ i, -C ≤ ip (bucketVec (H i)) (coord j C) := by
    intro i; rw [hval]; split_ifs <;> linarith
  have hmean : -C ≤ meanIp H (coord j C) := by
    unfold meanIp
    rw [le_div_iff₀ hcard]
    have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hge i)
    simp at this
    linarith
  have hsub : (Finset.univ.filter (fun i => aboveMean H (coord j C) i)) ⊆
      (Finset.univ.filter (fun i => j ∈ Finset.image (H i) Finset.univ)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra hni
    unfold aboveMean at hi
    rw [hval, if_neg hni] at hi
    linarith
  have h1 := Finset.card_le_card hsub
  unfold fracAbove
  rw [div_le_div_iff₀ hcard (by exact_mod_cast hn)]
  have h2 : ((Finset.univ.filter (fun i => aboveMean H (coord j C) i)).card : ℝ) * n ≤
      ((Finset.univ.filter (fun i => j ∈ Finset.image (H i) Finset.univ)).card : ℝ) * n := by
    have : ((Finset.univ.filter (fun i => aboveMean H (coord j C) i)).card : ℝ) ≤
        ((Finset.univ.filter (fun i => j ∈ Finset.image (H i) Finset.univ)).card : ℝ) := by
      exact_mod_cast h1
    nlinarith
  have h3 : ((Finset.univ.filter (fun i => j ∈ Finset.image (H i) Finset.univ)).card : ℝ) * n ≤
      (Fintype.card ι : ℝ) * k := by exact_mod_cast hj
  linarith
