import OMAStatements.S_mo_371218
import Mathlib

open OMA.S_mo_371218

lemma oma371218_map_sum {A ι : Type*} [AddCommMonoid A] (ψ : AddChar A ℂ) (s : Finset ι)
    (f : ι → A) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

lemma oma371218_orth {p m : ℕ} [Fact p.Prime] (v : Fin m → ZMod p) (hv : v ≠ 0) :
    ∑ x : Fin m → ZMod p, (ZMod.stdAddChar (N := p) (∑ j, v j * x j) : ℂ) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hv (funext h)
  have he : ∑ j', v j' * (Pi.single j (v j)⁻¹ : Fin m → ZMod p) j' = 1 := by
    simp [Pi.single_apply, hj]
  have hψ : (ZMod.stdAddChar (N := p) 1 : ℂ) ≠ 1 := by
    intro h
    have h0 := ZMod.injective_stdAddChar (N := p)
      (h.trans (AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))).symm)
    exact one_ne_zero h0
  have hshift : ∑ x : Fin m → ZMod p,
      (ZMod.stdAddChar (N := p) 1 : ℂ) * ZMod.stdAddChar (N := p) (∑ j, v j * x j)
      = ∑ x : Fin m → ZMod p, (ZMod.stdAddChar (N := p) (∑ j, v j * x j) : ℂ) := by
    refine Fintype.sum_equiv (Equiv.addRight (Pi.single j (v j)⁻¹ : Fin m → ZMod p)) _ _ ?_
    intro x
    have h1 : ∑ j', v j' * (x + (Pi.single j (v j)⁻¹ : Fin m → ZMod p)) j'
        = ∑ j', v j' * x j' + 1 := by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, he]
    show _ = (ZMod.stdAddChar (N := p)
      (∑ j', v j' * (x + (Pi.single j (v j)⁻¹ : Fin m → ZMod p)) j') : ℂ)
    rw [h1, AddChar.map_add_eq_mul, mul_comm]
  rw [← Finset.mul_sum] at hshift
  have h2 : ((ZMod.stdAddChar (N := p) 1 : ℂ) - 1) *
      ∑ x : Fin m → ZMod p, (ZMod.stdAddChar (N := p) (∑ j, v j * x j) : ℂ) = 0 := by
    linear_combination hshift
  rcases mul_eq_zero.1 h2 with h | h
  · exact absurd (sub_eq_zero.1 h) hψ
  · exact h

lemma oma371218_zero_sum {p m k : ℕ} [Fact p.Prime] (c : Fin k → Fin m → ZMod p)
    (hcov : ∀ x : Fin m → ZMod p, ∃ i, ∑ j, c i j * x j = 0) :
    ∃ S : Finset (Fin k), S.Nonempty ∧ ∀ j, ∑ i ∈ S, c i j = 0 := by
  classical
  by_contra hno
  push_neg at hno
  have hexp : ∀ x : Fin m → ZMod p,
      ∑ t : Finset (Fin k), (-1 : ℂ) ^ t.card *
        ZMod.stdAddChar (N := p) (∑ j, (∑ i ∈ t, c i j) * x j) = 0 := by
    intro x
    obtain ⟨i, hi⟩ := hcov x
    have h1 : ∏ i : Fin k, (-(ZMod.stdAddChar (N := p) (∑ j, c i j * x j) : ℂ) + 1) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [hi, AddChar.map_zero_eq_one]
      ring
    rw [Fintype.prod_add] at h1
    rw [← h1]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.prod_const_one, mul_one, Finset.prod_neg, ← oma371218_map_sum]
    congr 2
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
  have key : ∑ x : Fin m → ZMod p, ∑ t : Finset (Fin k), (-1 : ℂ) ^ t.card *
      ZMod.stdAddChar (N := p) (∑ j, (∑ i ∈ t, c i j) * x j) = 0 :=
    Finset.sum_eq_zero (fun x _ => hexp x)
  rw [Finset.sum_comm, Finset.sum_eq_single ∅] at key
  · simp at key
    exact (Fact.out : p.Prime).ne_zero key.1
  · intro t _ ht
    rw [← Finset.mul_sum]
    obtain ⟨j, hj⟩ := hno t (Finset.nonempty_iff_ne_empty.2 ht)
    rw [oma371218_orth (fun j => ∑ i ∈ t, c i j) (fun h => hj (congrFun h j)), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem OMA.solution : type_of% @OMA.S_mo_371218.main := by
  intro p m n k hp a b L hb hcov hrange
  have hfact : Fact p.Prime := ⟨hp⟩
  obtain ⟨S, hS, hz⟩ := oma371218_zero_sum (fun i j => (a i j : ZMod p)) hcov
  have hzero : ∀ j, ∑ i ∈ S, a i j = 0 := by
    intro j
    have h1 : ((∑ i ∈ S, a i j : ℤ) : ZMod p) = 0 := by
      push_cast
      exact hz j
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    obtain ⟨hlo, hhi⟩ := hrange j
    have h2 : ∑ i ∈ S, a i j ≤ ∑ i, max (a i j) 0 :=
      (Finset.sum_le_sum (fun i _ => le_max_left _ _)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun i _ _ => le_max_right _ _))
    have h3 : ∑ i ∈ S, -min (a i j) 0 ≤ ∑ i, -min (a i j) 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun i _ _ => neg_nonneg.2 (min_le_right _ _))
    have h4 : ∑ i ∈ S, min (a i j) 0 ≤ ∑ i ∈ S, a i j :=
      Finset.sum_le_sum (fun i _ => min_le_left _ _)
    simp only [Finset.sum_neg_distrib] at h3
    exact Int.eq_zero_of_abs_lt_dvd h1 (abs_lt.2 ⟨by linarith, by linarith⟩)
  refine ⟨S, hS, hzero, ?_⟩
  simp only [hb]
  rw [← map_sum]
  have h5 : (∑ i ∈ S, fun j => (a i j : ℝ)) = 0 := by
    funext j
    rw [Finset.sum_apply]
    simp only [Pi.zero_apply]
    exact_mod_cast hzero j
  rw [h5, map_zero]
