import OMAStatements.S_mo_363258
import Mathlib
-- Credit: @pankajarm

open scoped BigOperators

namespace OMA.X363258

theorem dsum {R C : Type} [CommRing R] [AddCommGroup C] [Module R C] :
    ∀ (r : ℕ) (j : Fin r → (C →ₗ[R] C)) (u : Fin r → R),
      (∀ a x, j a (j a x) = 0) → (∀ a b' x, j a (j b' x) + j b' (j a x) = 0) →
      ∀ x, ∑ a : Fin r, u a • j a (∑ b : Fin r, u b • j b x) = 0 := by
  intro r
  induction r with
  | zero => intro j u _ _ x; simp
  | succ r ih =>
    intro j u h1 h2 x
    have hih := ih (fun a => j a.succ) (fun a => u a.succ) (fun a x => h1 a.succ x)
      (fun a b x => h2 a.succ b.succ x) x
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [map_add, smul_add, Finset.sum_add_distrib, hih, add_zero]
    have hT : u 0 • j 0 (∑ b : Fin r, u b.succ • j b.succ x)
        + ∑ a : Fin r, u a.succ • j a.succ (u 0 • j 0 x) = 0 := by
      rw [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro a _
      rw [map_smul, map_smul, smul_smul, smul_smul, mul_comm (u a.succ), ← smul_add, h2,
        smul_zero]
    have h00 : u 0 • j 0 (u 0 • j 0 x) = 0 := by rw [map_smul, h1, smul_zero, smul_zero]
    rw [← hT, h00]
    abel

end OMA.X363258

open OMA.X363258 in
theorem OMA.solution : type_of% @OMA.S_mo_363258.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M C A _ _ _ d ι b j pair hd hι hb hj hpb hpj d_e b_BM b_ord
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro ω
      refine ⟨?_, ?_⟩
      · show d (d (ω 0)) = 0
        exact hd _
      · intro k
        cases k with
        | zero =>
          show d (d (ω 1) - ι (ω 0)) - ι (d (ω 0)) = _
          rw [map_sub, hd]; abel
        | succ k =>
          show d (d (ω (k + 2)) - ι (ω (k + 1))) - ι (d (ω (k + 1)) - ι (ω k)) = _
          rw [map_sub, map_sub, hd, hι]; abel
    · intro c
      refine ⟨?_, ?_⟩
      · show b (b (c 0)) = 0
        exact hb _
      · intro k
        cases k with
        | zero =>
          show b (b (c 1) - j (c 0)) - j (b (c 0)) = _
          rw [map_sub, hb]; abel
        | succ k =>
          show b (b (c (k + 2)) - j (c (k + 1))) - j (b (c (k + 1)) - j (c k)) = _
          rw [map_sub, map_sub, hb, hj]; abel
    · intro c k
      show b (b (c k) - j (c (k + 1))) - j (b (c (k + 1)) - j (c (k + 1 + 1))) = _
      rw [map_sub, map_sub, hb, hj]; abel
    · intro c x
      simp only [map_add, AddMonoidHom.add_apply, hpb, hpj]
      abel
    · intro N c ω hN
      have key : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), pair (b_ord c k) (ω k)
          = ∑ k ∈ Finset.range (n + 1), pair (c k) (d_e ω k) - pair (c (n + 1)) (ι (ω n)) := by
        intro n
        induction n with
        | zero =>
          simp only [zero_add, Finset.sum_range_one]
          show pair (b (c 0) - j (c 1)) (ω 0) = pair (c 0) (d (ω 0)) - _
          rw [map_sub, AddMonoidHom.sub_apply, hpb, hpj]
        | succ n ih =>
          rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (n + 1)]
          have h1 : b_ord c (n + 1) = b (c (n + 1)) - j (c (n + 1 + 1)) := rfl
          have h2 : d_e ω (n + 1) = d (ω (n + 1)) - ι (ω n) := rfl
          rw [h1, h2, map_sub, AddMonoidHom.sub_apply, hpb, hpj, map_sub]
          abel
      rw [Fin.sum_univ_eq_sum_range (fun k => pair (b_ord c k) (ω k)),
        Fin.sum_univ_eq_sum_range (fun k => pair (c k) (d_e ω k))]
      cases N with
      | zero => simp
      | succ n => rw [key, hN, map_zero, AddMonoidHom.zero_apply, sub_zero]
  · intro R C _ _ _ r b j u hb hj hjj b_e x
    have hD := dsum r j u hj hjj x
    simp only [b_e]
    simp only [map_sub, smul_sub, Finset.sum_sub_distrib, hD, sub_zero]
    simp only [map_sum, map_smul, hb, smul_add, Finset.sum_add_distrib]
    abel
  · intro bS jS b_eS N0 S0 e0 σ0
    have hbS0 : ∀ v, v 2 = 0 → bS v = 0 := by
      intro v hv; funext i; fin_cases i <;> simp [bS, hv]
    have hjS0 : ∀ v, v 2 = 0 → jS v = 0 := by
      intro v hv; funext i; fin_cases i <;> simp [jS, hv]
    have hbS2 : ∀ v, bS v 2 = 0 := fun v => rfl
    have hjS2 : ∀ v, jS v 2 = 0 := fun v => rfl
    have hbS1 : ∀ v, bS v 1 = -v 2 := fun v => rfl
    have hjS1 : ∀ v, jS v 1 = 0 := fun v => rfl
    have hbS0' : ∀ v, bS v 0 = v 2 := fun v => rfl
    have hjS0' : ∀ v, jS v 0 = 0 := fun v => rfl
    have he0 : ∀ c i, b_eS c 0 i = bS (c 0) i := fun c i => rfl
    have hes : ∀ c k i, b_eS c (k + 1) i = bS (c (k + 1)) i - jS (c k) i := fun c k i => rfl
    have hcomp : ∀ c k, b_eS c k 2 = 0 := by
      intro c k
      cases k with
      | zero => rw [he0, hbS2]
      | succ k => rw [hes, hbS2, hjS2, sub_zero]
    have hzero : ∀ c, (∀ k, c k 2 = 0) → b_eS c = 0 := by
      intro c hc
      funext k i
      cases k with
      | zero => rw [he0, hbS0 _ (hc 0)]; rfl
      | succ k => rw [hes, hbS0 _ (hc _), hjS0 _ (hc _)]; rfl
    have hcyc : ∀ z, b_eS z = 0 → ∀ k, z k 2 = 0 := by
      intro z hz k
      have h0 := congrFun (congrFun hz k) 0
      cases k with
      | zero => rw [he0, hbS0'] at h0; exact h0
      | succ k => rw [hes, hbS0', hjS0', sub_zero] at h0; exact h0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v; exact hbS0 _ (hbS2 v)
    · intro v; exact hjS0 _ (hjS2 v)
    · intro v i
      rw [hbS0 _ (hjS2 v), hjS0 _ (hbS2 v)]; rfl
    · intro c; exact hzero _ (hcomp c)
    · intro eConst
      refine ⟨?_, ?_, ?_⟩
      · funext i; fin_cases i <;> rfl
      · funext i; fin_cases i <;> rfl
      · intro k
        funext i
        rw [hes]
        have h1 : eConst (k + 2) = 0 := by simp [eConst]
        have h2 : eConst (k + 1) = 0 := by simp [eConst]
        rw [show k + 1 + 1 = k + 2 from rfl, h1, h2]
        fin_cases i <;> rfl
    · intro z hz k
      exact ⟨hcyc z hz k, hbS0 _ (hcyc z hz k)⟩
    · intro z hz
      let w : ℕ → Fin 4 → ℤ := fun k i => if i = 2 then z k 1 else 0
      have hw2 : ∀ k, w k 2 = z k 1 := fun k => rfl
      refine ⟨fun k i => z k i + b_eS w k i, w, ?_, ?_, fun k i => rfl, ?_⟩
      · refine hzero (fun k i => z k i + b_eS w k i) ?_
        intro k
        show z k 2 + b_eS w k 2 = 0
        rw [hcomp, hcyc z hz k, add_zero]
      · intro k
        refine ⟨?_, ?_⟩
        · show z k 1 + b_eS w k 1 = 0
          cases k with
          | zero => rw [he0, hbS1, hw2]; ring
          | succ k => rw [hes, hbS1, hjS1, hw2]; ring
        · show z k 2 + b_eS w k 2 = 0
          rw [hcomp, hcyc z hz k, add_zero]
      · intro K hK k hk
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        have hwm : ∀ m, K ≤ m → w m = 0 := by
          intro m hm
          funext i
          simp [w, hK m hm]
        funext i
        show z (m + 1) i + b_eS w (m + 1) i = 0
        rw [hes, hwm (m + 1) (by omega), hwm m (by omega), hK (m + 1) (by omega)]
        fin_cases i <;> rfl
    · intro z₁ z₂ w h₁ h₂ h
      have hw : ∀ k, w k 2 = 0 := by
        intro k
        have := h k 1
        rw [(h₁ k).1, (h₂ k).1] at this
        cases k with
        | zero => rw [he0, hbS1] at this; linarith
        | succ k => rw [hes, hbS1, hjS1] at this; linarith
      have := hzero w hw
      funext k i
      have := h k i
      rw [hzero w hw] at this
      have h0 : (0 : ℕ → Fin 4 → ℤ) k i = 0 := rfl
      rw [h0] at this
      linarith
