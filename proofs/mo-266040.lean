import OMAStatements.S_mo_266040

/-! Fixed configurations of a full shift are exactly the constants. -/
open OMA.S_mo_266040 hiding main

namespace MO266040

lemma leastSize (G : Type*) [Group G] (d n : ℕ) : IsLeast (sizes G d n) (d^n) := by
  classical
  constructor
  · let e : (Fin n → Fin d) ≃ Fin (d^n) := Fintype.equivFinOfCardEq (by simp)
    refine ⟨fun f x => e (fun i => f i x), ?_, ?_, fun _ _ _ => rfl⟩
    · apply continuous_pi
      intro x
      exact (continuous_of_discreteTopology (f := e)).comp
        (continuous_pi fun i => (continuous_apply x).comp (continuous_apply i))
    · intro f h he
      funext i x
      exact congrFun (e.injective (congrFun he x)) i
  · rintro m ⟨F, _, hF, hE⟩
    let c : (Fin n → Fin d) → (Fin n → G → Fin d) := fun a i _ => a i
    have hc (a : Fin n → Fin d) (x : G) : F (c a) 1 = F (c a) x := by
      simpa only [c, one_mul] using hE x (c a) 1
    have inj : Function.Injective (fun a : Fin n → Fin d => F (c a) 1) := by
      intro a b hab
      have eqF : F (c a) = F (c b) := by
        funext x
        exact (hc a x).symm.trans (hab.trans (hc b x))
      exact funext fun i => congrFun (congrFun (hF eqF) i) 1
    simpa using Fintype.card_le_of_injective _ inj

end MO266040

theorem OMA.solution : type_of% @OMA.S_mo_266040.main := by
  intro G _ _ d
  refine ⟨fun n => d^n, MO266040.leastSize G d, ?_⟩
  apply Filter.Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  simp only [Nat.cast_pow]
  exact (Real.pow_rpow_inv_natCast (Nat.cast_nonneg d) (by omega : n ≠ 0)).symm
