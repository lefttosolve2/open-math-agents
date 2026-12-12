import OMAStatements.S_mo_363258
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Tactic

open OMA.S_mo_363258

namespace OMA.P_mo_363258

lemma square_shift {M : Type} [AddCommGroup M] (d j : M →+ M)
    (hd : ∀ x, d (d x) = 0) (hj : ∀ x, j (j x) = 0) (v : ℕ → M) :
    let D : (ℕ → M) → ℕ → M := fun x k =>
      match k with
      | 0 => d (x 0)
      | k + 1 => d (x (k + 1)) - j (x k)
    D (D v) 0 = 0 ∧ ∀ k, D (D v) (k + 1) = -(d (j (v k)) + j (d (v k))) := by
  intro D
  refine ⟨hd _, ?_⟩
  intro k
  cases k <;> simp only [D, map_sub, hd, hj, sub_zero] <;> abel

lemma sum_square {R C : Type} [CommRing R] [AddCommGroup C] [Module R C]
    {r : ℕ} (j : Fin r → C →ₗ[R] C) (u : Fin r → R)
    (hj : ∀ a x, j a (j a x) = 0)
    (ha : ∀ a b x, j a (j b x) + j b (j a x) = 0) :
    ∀ (s : Finset (Fin r)) (x : C),
      (∑ a ∈ s, u a • j a (∑ b ∈ s, u b • j b x)) = 0 := by
  classical
  let T (s : Finset (Fin r)) : C →ₗ[R] C := ∑ a ∈ s, u a • j a
  have hT (s : Finset (Fin r)) (x : C) : T s x = ∑ a ∈ s, u a • j a x := by
    simp [T, LinearMap.sum_apply]
  have hanti (s : Finset (Fin r)) (a : Fin r) (x : C) :
      j a (T s x) + T s (j a x) = 0 := by
    simp only [hT, map_sum, LinearMap.map_smul, ← Finset.sum_add_distrib, ← smul_add,
      ha, smul_zero, Finset.sum_const_zero]
  have hsq (s : Finset (Fin r)) (x : C) : T s (T s x) = 0 := by
    induction s using Finset.induction_on with
    | empty => simp [T]
    | @insert a s h IH =>
      have hi (y : C) : T (insert a s) y = u a • j a y + T s y := by
        simp [hT, Finset.sum_insert h]
      rw [hi, hi x]
      simp only [map_add, LinearMap.map_smul, hj, IH, smul_zero, zero_add, add_zero,
        ← smul_add, hanti]
  intro s x
  simpa only [hT] using hsq s x

end OMA.P_mo_363258

open OMA.P_mo_363258

theorem OMA.solution : type_of% @OMA.S_mo_363258.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M C A _ _ _ d ι b j pair hd hι hb hj hB hJ d_e b_BM b_ord
    refine ⟨square_shift d ι hd hι, square_shift b j hb hj, ?_, ?_, ?_⟩
    · intro c k
      simp only [b_ord, map_sub, hb, hj, sub_zero]
      abel
    · intro c x
      simp only [map_add, AddMonoidHom.add_apply, hB, hJ]
      abel
    · intro N c ω hN
      simp only [b_ord, map_sub, AddMonoidHom.sub_apply, hB, hJ, Finset.sum_sub_distrib]
      cases N with
      | zero => simp
      | succ n =>
        rw [Fin.sum_univ_castSucc (fun k : Fin (n + 1) => pair (c (k.val + 1)) (ι (ω k.val))),
          Fin.sum_univ_succ (fun k : Fin (n + 1) => pair (c k.val) (d (ω k.val))),
          Fin.sum_univ_succ (fun k : Fin (n + 1) => pair (c k.val) (d_e ω k.val))]
        simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_last, d_e,
          hN, map_zero, AddMonoidHom.zero_apply, map_sub, Finset.sum_sub_distrib, add_zero]
        abel
  · intro R C _ _ _ r b j u hb hj ha b_e x
    simp only [b_e, map_sub, hb, map_sum, LinearMap.map_smul, Finset.sum_sub_distrib,
      smul_sub, sub_zero, zero_sub, smul_add, Finset.sum_add_distrib]
    have hs := sum_square j u hj ha Finset.univ x
    simp only [map_sum, LinearMap.map_smul] at hs
    rw [hs, sub_zero]
    abel
  · intro bS jS b_eS N0 S0 e0 σ0
    have htwo (c : ℕ → Fin 4 → ℤ) (k : ℕ) : b_eS c k 2 = 0 := by
      cases k <;> simp [b_eS, bS, jS]
    have hone (c : ℕ → Fin 4 → ℤ) (k : ℕ) : b_eS c k 1 = -c k 2 := by
      cases k <;> simp [b_eS, bS, jS]
    have vanish (c : ℕ → Fin 4 → ℤ) (h : ∀ k, c k 2 = 0) : b_eS c = 0 := by
      funext k i
      cases k <;> fin_cases i <;> simp [b_eS, bS, jS, h]
    have coeff (c : ℕ → Fin 4 → ℤ) (h : b_eS c = 0) (k : ℕ) : c k 2 = 0 := by
      have hh := congrFun (congrFun h k) 1
      rw [hone] at hh
      simpa using hh
    refine ⟨?_, ?_, ?_, fun c => vanish _ (htwo c), ?_, ?_, ?_, ?_⟩
    · intro v
      funext i
      fin_cases i <;> simp [bS]
    · intro v
      funext i
      fin_cases i <;> simp [jS]
    · intro v i
      fin_cases i <;> simp [bS, jS]
    · intro eConst
      refine ⟨?_, ?_, ?_⟩
      · funext i
        fin_cases i <;> simp [eConst, b_eS, bS, e0, N0, S0]
      · funext i
        fin_cases i <;> simp [eConst, b_eS, bS, jS, e0, σ0]
      · intro k
        funext i
        fin_cases i <;> simp [eConst, b_eS, bS, jS]
    · intro z hz k
      refine ⟨coeff z hz k, ?_⟩
      funext i
      fin_cases i <;> simp [bS, coeff z hz]
    · intro z hz
      let w : ℕ → Fin 4 → ℤ := fun k i => if i = 2 then z k 1 else 0
      let z' : ℕ → Fin 4 → ℤ := fun k i => z k i + b_eS w k i
      have hz' (k : ℕ) : z' k 2 = 0 := by
        simp [z', htwo, coeff z hz]
      refine ⟨z', w, vanish z' hz', fun k => ⟨?_, hz' k⟩, fun k i => rfl, ?_⟩
      · simp [z', hone, w]
      · intro K h k hk
        have hcur := h k (by omega)
        cases k with
        | zero => omega
        | succ k =>
          have hprev := h k (by omega)
          funext i
          fin_cases i <;> simp [z', w, b_eS, bS, jS, hcur, hprev]
    · intro z₁ z₂ w h₁ h₂ h
      have hw (k : ℕ) : w k 2 = 0 := by
        have hh := h k 1
        rw [(h₁ k).1, (h₂ k).1, hone, sub_self] at hh
        simpa using hh.symm
      rw [vanish w hw] at h
      funext k i
      exact sub_eq_zero.mp (h k i)
