import OMAStatements.S_mo_507754
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_507754.main := by
  intro F hF G hFG
  classical
  have hC : IsCyclic G := inferInstance
  obtain ⟨t, ht⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  refine ⟨t, by simpa [Nat.card_eq_fintype_card] using ht, ?_⟩
  intro i
  let φ : G →* F :=
    { toFun := fun g => (g.val.val : F) ^ i
      map_one' := by simp
      map_mul' := by
        intro x y
        simp [mul_pow] }
  have hφ : φ = 1 ↔ Fintype.card G ∣ i := by
    constructor
    · intro hf
      have htg : (t.val.val : F) ^ i = 1 := by
        have he := congrArg (fun f : G →* F => f t) hf
        simpa [φ] using he
      have ht' : t ^ i = 1 := by
        apply Subtype.ext
        apply Units.ext
        simpa using htg
      have htdiv : orderOf t ∣ i :=
        (orderOf_dvd_iff_pow_eq_one).mpr ht'
      simpa [ht, Nat.card_eq_fintype_card] using htdiv
    · intro hi
      apply MonoidHom.ext
      intro g
      have hd : orderOf g ∣ i := (orderOf_dvd_card (x := g)).trans hi
      have he : g ^ i = 1 := (orderOf_dvd_iff_pow_eq_one).mp hd
      change (g.val.val : F) ^ i = 1
      have he' := congrArg (fun (a : G) => (a.val.val : F)) he
      simpa using he'
  calc
    (∑ g : G, (g.val.val : F) ^ i) = ∑ g : G, φ g := rfl
    _ = if φ = 1 then (Fintype.card G : F) else 0 := by simpa only [Nat.cast_ite, Nat.cast_zero] using (sum_hom_units φ)
    _ = if Fintype.card G ∣ i then (Fintype.card G : F) else 0 := by simp only [hφ]
