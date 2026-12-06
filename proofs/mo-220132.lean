import OMAStatements.S_mo_220132

/-!
Proof of OMA.S_mo_220132.main:
1. The determinant of `σ.permMatrix ℝ` equals `(σ.sign : ℤ)` cast to `ℝ`.
2. For `n ≥ 2`, the swap of `0` and `1` in `Fin n` has determinant `-1`.
3. For any topological division ring `K`, the associated bundle over a point `Quot (Rel n K)` is
   homeomorphic to `Fin n → K` via `[g, v] ↦ v ∘ g`, and each fiber `g` acts linearly via
   `v ↦ v ∘ g`.
-/

open OMA.S_mo_220132

theorem OMA.solution : type_of% @OMA.S_mo_220132.main := by
  refine ⟨?_, ?_⟩
  · intro n σ
    simp [Equiv.Perm.permMatrix]
  · intro n hn
    refine ⟨?_, ?_⟩
    · refine ⟨Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, ?_⟩
      have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
      rw [Matrix.det_permutation, Equiv.Perm.sign_swap hne]
      norm_num
    · intro K _ _
      let f : G n × (Fin n → K) → (Fin n → K) := fun p => p.2 ∘ p.1
      have hf : ∀ p q : G n × (Fin n → K), Rel n K p q → f p = f q := by
        rintro p q ⟨h, hq1, hq2⟩
        funext i
        change p.2 (p.1 i) = q.2 (q.1 i)
        rw [hq1, hq2]
        simp [Equiv.Perm.mul_apply]
      have hf_cont : Continuous f := by
        refine continuous_pi fun i => continuous_iff_continuousAt.mpr fun ⟨g, v⟩ => ?_
        have hnhds : {p : G n × (Fin n → K) | p.1 = g} ∈ nhds (g, v) :=
          continuous_fst.continuousAt.preimage_mem_nhds
            ((isOpen_discrete ({g} : Set (G n))).mem_nhds (Set.mem_singleton g))
        have hbase : ContinuousAt (fun p : G n × (Fin n → K) => p.2 (g i)) (g, v) :=
          ((continuous_apply (g i)).comp continuous_snd).continuousAt
        refine hbase.congr (Filter.Eventually.mono hnhds fun p hp => ?_)
        change p.2 (g i) = p.2 (p.1 i)
        rw [hp]
      let T : Quot (Rel n K) ≃ₜ (Fin n → K) :=
        { toFun := Quot.lift f hf
          invFun := fun v => Quot.mk (Rel n K) (1, v)
          left_inv := fun x => Quot.inductionOn x fun ⟨g, v⟩ => by
            apply Eq.symm
            apply Quot.sound
            refine ⟨g⁻¹, by simp, ?_⟩
            funext i
            rfl
          right_inv := fun v => by
            change v ∘ (1 : G n) = v
            ext i
            rfl
          continuous_toFun := continuous_quot_lift _ hf_cont
          continuous_invFun := continuous_quot_mk.comp (continuous_const.prodMk continuous_id) }
      refine ⟨T, fun g => ?_⟩
      refine ⟨{
        toFun := fun v => v ∘ g
        invFun := fun v => v ∘ g.symm
        left_inv := fun v => by funext i; simp
        right_inv := fun v => by funext i; simp
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }, fun _ => rfl⟩
