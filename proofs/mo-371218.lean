import OMAStatements.S_mo_371218

namespace OMA.X_mo_371218
open OMA.S_mo_371218

theorem psum {ι A : Type} [AddCommMonoid A] (ψ : AddChar A ℂ) (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem orth (p m : ℕ) [Fact p.Prime] (v : Fin m → ZMod p) :
    ∑ x : Fin m → ZMod p, ZMod.stdAddChar (∑ j, v j * x j) =
      if v = 0 then (p : ℂ) ^ m else 0 := by
  have hprim := ZMod.isPrimitive_stdAddChar p
  have e1 : ∀ x : Fin m → ZMod p, ZMod.stdAddChar (∑ j, v j * x j) =
      ∏ j, ZMod.stdAddChar (x j * v j) := by
    intro x; rw [psum]; congr 1; funext j; rw [mul_comm]
  simp_rw [e1]
  rw [← Fintype.prod_sum (fun j t => (ZMod.stdAddChar (t * v j) : ℂ))]
  simp_rw [AddChar.sum_mulShift _ hprim, ZMod.card]
  by_cases hv : v = 0
  · subst hv; simp
  · rw [if_neg hv]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    have hj' : v j ≠ 0 := hj
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj'])

theorem zero_sum_mod (p m k : ℕ) [Fact p.Prime] (a : Fin k → Fin m → ℤ) (hc : CoversMod p a) :
    ∃ S : Finset (Fin k), S.Nonempty ∧ ∀ j, (∑ i ∈ S, (a i j : ZMod p)) = 0 := by
  classical
  by_contra hno
  push_neg at hno
  let ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  let sv : Finset (Fin k) → Fin m → ZMod p := fun S j => ∑ i ∈ S, (a i j : ZMod p)
  have hsv : ∀ S : Finset (Fin k), S ≠ ∅ → sv S ≠ 0 := by
    intro S hS h0
    obtain ⟨j, hj⟩ := hno S (Finset.nonempty_iff_ne_empty.mpr hS)
    exact hj (congrFun h0 j)
  have hx : ∀ x : Fin m → ZMod p,
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
        (-1 : ℂ) ^ S.card * ψ (∑ j, sv S j * x j) = 0 := by
    intro x
    have h0 : ∏ i, (-ψ (∑ j, (a i j : ZMod p) * x j) + 1) = 0 := by
      obtain ⟨i, hi⟩ := hc x
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, AddChar.map_zero_eq_one]; ring)
    rw [Finset.prod_add] at h0
    rw [← h0]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.prod_const_one, mul_one, Finset.prod_neg, ← psum]
    congr 2
    simp only [sv, Finset.sum_mul]
    exact Finset.sum_comm
  have htot : ∑ x : Fin m → ZMod p, ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
      (-1 : ℂ) ^ S.card * ψ (∑ j, sv S j * x j) = 0 := Finset.sum_eq_zero (fun x _ => hx x)
  rw [Finset.sum_comm] at htot
  simp_rw [← Finset.mul_sum] at htot
  simp only [ψ] at htot
  simp_rw [orth p m] at htot
  rw [Finset.sum_eq_single ∅] at htot
  · have : sv ∅ = 0 := by funext j; simp [sv]
    rw [if_pos this] at htot
    simp at htot
    exact (Fact.out : p.Prime).ne_zero htot.1
  · intro S _ hS
    rw [if_neg (hsv S hS), mul_zero]
  · intro h; exact absurd (Finset.empty_mem_powerset _) h

end OMA.X_mo_371218

open OMA.X_mo_371218 OMA.S_mo_371218 in
theorem OMA.solution : type_of% @OMA.S_mo_371218.main := by
  intro p m n k hp a b L hb hc hr
  haveI := Fact.mk hp
  obtain ⟨S, hS, hz⟩ := zero_sum_mod p m k a hc
  have hz' : ∀ j, (∑ i ∈ S, a i j) = 0 := by
    intro j
    have hdvd : (p : ℤ) ∣ ∑ i ∈ S, a i j := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact hz j
    have hlo : ∑ i, min (a i j) 0 ≤ ∑ i ∈ S, a i j := by
      have e := Finset.sum_sdiff (Finset.subset_univ S) (f := fun i => min (a i j) 0)
      have hn : ∑ i ∈ Finset.univ \ S, min (a i j) 0 ≤ 0 :=
        Finset.sum_nonpos (fun i _ => min_le_right _ _)
      calc ∑ i, min (a i j) 0 ≤ ∑ i ∈ S, min (a i j) 0 := by linarith
        _ ≤ ∑ i ∈ S, a i j := Finset.sum_le_sum (fun i _ => min_le_left _ _)
    have hhi : ∑ i ∈ S, a i j ≤ ∑ i, max (a i j) 0 := by
      calc ∑ i ∈ S, a i j ≤ ∑ i ∈ S, max (a i j) 0 := Finset.sum_le_sum (fun i _ => le_max_left _ _)
        _ ≤ ∑ i, max (a i j) 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
              (fun i _ _ => le_max_right _ _)
    obtain ⟨h1, h2⟩ := hr j
    obtain ⟨c, hc'⟩ := hdvd
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    rw [hc'] at hlo hhi ⊢
    have hc1 : c < 1 := by
      by_contra h; push_neg at h; nlinarith
    have hc2 : -1 < c := by
      by_contra h; push_neg at h; nlinarith
    have : c = 0 := by omega
    rw [this, mul_zero]
  refine ⟨S, hS, hz', ?_⟩
  have : (∑ i ∈ S, b i) = L (∑ i ∈ S, fun j => (a i j : ℝ)) := by
    rw [map_sum]; exact Finset.sum_congr rfl (fun i _ => hb i)
  rw [this]
  have h0 : (∑ i ∈ S, fun j => (a i j : ℝ)) = 0 := by
    funext j
    rw [Finset.sum_apply, Pi.zero_apply]
    exact_mod_cast hz' j
  rw [h0, map_zero]
