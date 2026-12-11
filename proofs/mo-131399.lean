import OMAStatements.S_mo_131399
import Mathlib.Tactic

namespace OMA.P_mo_131399

open OMA.S_mo_131399

universe u

private def towerRec {R : Type u} [Ring R] {E : ℕ → Type u} [∀ n, AddCommGroup (E n)]
    [∀ n, Module R (E n)] (p : ∀ n, E (n + 1) →ₗ[R] E n) (s : ∀ n, E n →ₗ[R] E (n + 1))
    (b : E 0) (k : ∀ n, LinearMap.ker (p n)) : ∀ n, E n
  | 0 => b
  | n + 1 => s n (towerRec p s b k n) + (k n).val

private lemma towerRec_compat {R : Type u} [Ring R] {E : ℕ → Type u} [∀ n, AddCommGroup (E n)]
    [∀ n, Module R (E n)] (p : ∀ n, E (n + 1) →ₗ[R] E n) (s : ∀ n, E n →ₗ[R] E (n + 1))
    (hs : ∀ n x, p n (s n x) = x) (b : E 0) (k : ∀ n, LinearMap.ker (p n)) :
    towerRec p s b k ∈ compatible p := by
  intro n
  simp [towerRec, map_add, hs]

lemma main_proof : type_of% @OMA.S_mo_131399.main := by
  intro R _
  refine ⟨?_, ?_, ?_⟩
  · intro E B _ _ _ _ p
    refine ⟨?_, ?_⟩
    · intro g
      have hadd : ∀ t : fibers p, g.add t = t.val.1 + t.val.2 - g.zero (p t.val.1) := by
        intro t
        have ht : p t.val.1 = p t.val.2 := sub_eq_zero.mp t.property
        set z : E := g.zero (p t.val.1)
        have hz : p z = p t.val.1 := g.over_zero (p t.val.1)
        let t₁ : fibers p := ⟨(t.val.1, z), by simpa [fibers] using sub_eq_zero.mpr hz.symm⟩
        let t₂ : fibers p := ⟨(z, t.val.2), by simpa [fibers] using sub_eq_zero.mpr (hz.trans ht)⟩
        let t₀ : fibers p := ⟨(z, z), by simp [fibers]⟩
        have hdecomp : t = t₁ + t₂ - t₀ := by
          apply Subtype.ext
          apply Prod.ext <;> simp [t₁, t₂, t₀]
        have h1 : g.add t₁ = t.val.1 := g.right_unit t.val.1
        have h2 : g.add t₂ = t.val.2 := by
          have := g.left_unit t.val.2
          simpa [t₂, z, ht] using this
        have h0 : g.add t₀ = z := by
          have := g.left_unit z
          simpa [t₀, hz] using this
        conv_lhs => rw [hdecomp]
        rw [map_sub, map_add, h1, h2, h0]
      refine ⟨hadd, ?_⟩
      intro x
      have hinv := g.inverse x
      rw [hadd] at hinv
      dsimp only at hinv
      have h1 := congrArg (fun y => y + g.zero (p x) - x) hinv
      abel_nf at h1 ⊢
      exact h1
    · intro s hs
      refine ⟨?_, ?_⟩
      · let addMap : fibers p →ₗ[R] E :=
          { toFun := fun t => t.val.1 + t.val.2 - s (p t.val.1)
            map_add' := fun x y => by
              simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, map_add]
              abel
            map_smul' := fun r x => by
              simp only [SetLike.val_smul, Prod.smul_fst, Prod.smul_snd, map_smul,
                RingHom.id_apply, smul_add, smul_sub] }
        let negMap : E →ₗ[R] E :=
          { toFun := fun x => s (p x) + s (p x) - x
            map_add' := fun x y => by
              simp only [map_add]
              abel
            map_smul' := fun r x => by
              simp only [map_smul, RingHom.id_apply, smul_add, smul_sub] }
        refine ⟨{
          zero := s
          add := addMap
          neg := negMap
          over_zero := hs
          over_add := fun t => by
            have ht : p t.val.1 = p t.val.2 := sub_eq_zero.mp t.property
            simp [addMap, map_sub, map_add, hs, ht]
          over_neg := fun x => by
            simp [negMap, map_sub, map_add, hs]
          left_unit := fun x => by
            simp [addMap, hs]
          right_unit := fun x => by
            simp [addMap]
          assoc := fun t v h => by
            have ht : p t.val.1 = p t.val.2 := sub_eq_zero.mp t.property
            simp only [addMap, LinearMap.coe_mk, AddHom.coe_mk]
            have hpt : p (t.val.1 + t.val.2 - s (p t.val.1)) = p t.val.1 := by
              simp [map_sub, map_add, hs, ht]
            rw [hpt, ht, h]
            abel
          comm := fun t => by
            have ht : p t.val.1 = p t.val.2 := sub_eq_zero.mp t.property
            simp only [addMap, LinearMap.coe_mk, AddHom.coe_mk, ht]
            abel
          inverse := fun x => by
            simp only [addMap, negMap, LinearMap.coe_mk, AddHom.coe_mk]
            abel
        }, rfl⟩
      · let e : E ≃ₗ[R] B × LinearMap.ker p :=
          { toFun := fun x => (p x, ⟨x - s (p x), by simp [map_sub, hs]⟩)
            map_add' := fun x y => by
              apply Prod.ext
              · exact map_add p x y
              · apply Subtype.ext
                simp only [Prod.snd_add, Submodule.coe_add, map_add]
                abel
            map_smul' := fun r x => by
              apply Prod.ext
              · exact map_smul p r x
              · apply Subtype.ext
                simp only [Prod.smul_snd, SetLike.val_smul, map_smul, RingHom.id_apply, smul_sub]
            invFun := fun y => s y.1 + y.2.val
            left_inv := fun x => by
              simp
            right_inv := fun ⟨b, ⟨k, hk⟩⟩ => by
              apply Prod.ext
              · simp [map_add, hs, LinearMap.mem_ker.mp hk]
              · apply Subtype.ext
                simp [map_add, hs, LinearMap.mem_ker.mp hk] }
        refine ⟨e, fun x => rfl, fun b => ?_⟩
        apply Prod.ext
        · exact hs b
        · apply Subtype.ext
          simp [e, hs]
  · intro K L B _ _ _ _ _ _
    let toF : (K →ₗ[R] L) →
        {f : (B × K) →ₗ[R] (B × L) // (∀ x, (f x).1 = x.1) ∧ (∀ b, f (b, 0) = (b, 0))} :=
      fun f =>
        ⟨{ toFun := fun x => (x.1, f x.2)
           map_add' := fun x y => by simp
           map_smul' := fun r x => by simp },
         ⟨fun _ => rfl, fun b => by simp⟩⟩
    let invF : {f : (B × K) →ₗ[R] (B × L) // (∀ x, (f x).1 = x.1) ∧ (∀ b, f (b, 0) = (b, 0))} →
        (K →ₗ[R] L) :=
      fun g =>
        { toFun := fun k => (g.val (0, k)).2
          map_add' := fun k₁ k₂ => by
            have h : ((0 : B), k₁ + k₂) = ((0 : B), k₁) + ((0 : B), k₂) := by simp
            rw [h, map_add, Prod.snd_add]
          map_smul' := fun r k => by
            have h : ((0 : B), r • k) = r • ((0 : B), k) := by simp
            rw [h, map_smul]
            rfl }
    refine ⟨{
      toFun := toF
      invFun := invF
      left_inv := fun f => by
        ext k
        rfl
      right_inv := fun g => by
        apply Subtype.ext
        apply LinearMap.ext
        rintro ⟨b, k⟩
        apply Prod.ext
        · simp [toF, g.property.1]
        · have hdecomp : (b, k) = (b, (0 : K)) + ((0 : B), k) := by simp
          calc ((toF (invF g)).val (b, k)).2
              = (g.val (0, k)).2 := rfl
            _ = (g.val (b, 0)).2 + (g.val (0, k)).2 := by rw [g.property.2 b]; simp
            _ = (g.val ((b, 0) + (0, k))).2 := by rw [map_add, Prod.snd_add]
            _ = (g.val (b, k)).2 := by rw [← hdecomp]
    }, fun _ _ => rfl⟩
  · intro E _ _ p s hs
    let e : compatible p ≃ₗ[R] (E 0 × (∀ n, LinearMap.ker (p n))) :=
      { toFun := fun x =>
          (x.val 0, fun n => ⟨x.val (n + 1) - s n (x.val n), by
            simp [map_sub, hs, x.property n]⟩)
        map_add' := fun x y => by
          apply Prod.ext
          · rfl
          · ext n
            simp only [Prod.snd_add, Pi.add_apply, Submodule.coe_add, map_add]
            abel
        map_smul' := fun r x => by
          apply Prod.ext
          · rfl
          · ext n
            simp only [Prod.smul_snd, Pi.smul_apply, SetLike.val_smul, map_smul,
              RingHom.id_apply, smul_sub]
        invFun := fun y => ⟨towerRec p s y.1 y.2, towerRec_compat p s hs y.1 y.2⟩
        left_inv := fun x => by
          apply Subtype.ext
          funext n
          induction n with
          | zero => rfl
          | succ n ih =>
            dsimp only at ih ⊢
            change s n (towerRec p s (x.val 0) _ n) + (x.val (n + 1) - s n (x.val n)) = x.val (n + 1)
            rw [ih]
            abel
        right_inv := fun ⟨b, k⟩ => by
          apply Prod.ext
          · rfl
          · ext n
            simp [towerRec] }
    exact ⟨e, fun x => ⟨rfl, fun _ => rfl⟩⟩

end OMA.P_mo_131399

theorem OMA.solution : type_of% @OMA.S_mo_131399.main :=
  OMA.P_mo_131399.main_proof
