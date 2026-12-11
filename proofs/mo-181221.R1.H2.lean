import OMAReductions.R_mo_181221_R1

namespace OMA.P_mo_181221_R1_H2

theorem main : OMA.R_mo_181221_R1.H2 := by
  intro R _ M _ _ d A B C hAB hBC hdA
  have hAd : A ≤ A.comap d := fun x hx => hdA x hx
  let U1 : Submodule R M := B ⊓ A.comap d ⊔ A
  let K1 : Submodule R U1 := (B ⊓ C.map d ⊔ A).comap U1.subtype
  let U2 : Submodule R M := C ⊓ A.comap d ⊔ A
  let K2 : Submodule R U2 := (C ⊓ C.map d ⊔ A).comap U2.subtype
  let U3 : Submodule R M := C ⊓ A.comap d
  let K3 : Submodule R U3 := (B ⊓ A.comap d ⊔ C ⊓ C.map d).comap U3.subtype
  have hU12 : U1 ≤ U2 := sup_le_sup_right (inf_le_inf_right (A.comap d) hBC) A
  have hU23 : U2 ≤ U3 := sup_le le_rfl (le_inf (hAB.trans hBC) hAd)
  have hK12 : K1 ≤ K2.comap (Submodule.inclusion hU12) := by
    intro x hx
    change (x : M) ∈ C ⊓ C.map d ⊔ A
    exact (sup_le_sup_right (inf_le_inf_right (C.map d) hBC) A) hx
  have hK23 : K2 ≤ K3.comap (Submodule.inclusion hU23) := by
    intro x hx
    change (x : M) ∈ B ⊓ A.comap d ⊔ C ⊓ C.map d
    exact (sup_le le_sup_right ((le_inf hAB hAd).trans le_sup_left)) hx
  let i : (U1 ⧸ K1) →ₗ[R] (U2 ⧸ K2) :=
    Submodule.mapQ K1 K2 (Submodule.inclusion hU12) hK12
  let π : (U2 ⧸ K2) →ₗ[R] (U3 ⧸ K3) :=
    Submodule.mapQ K2 K3 (Submodule.inclusion hU23) hK23
  refine ⟨i, π, ?_, ?_, ?_⟩
  · -- Injectivity of i
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K1 q
    rw [LinearMap.mem_ker] at hq
    change Submodule.Quotient.mk (Submodule.inclusion hU12 x) = (0 : U2 ⧸ K2) at hq
    rw [Submodule.Quotient.mk_eq_zero] at hq
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    change (x : M) ∈ B ⊓ C.map d ⊔ A
    obtain ⟨b, hb, a1, ha1, hba1⟩ := Submodule.mem_sup.mp x.2
    obtain ⟨c, hc, a2, ha2, hca2⟩ := Submodule.mem_sup.mp hq
    have hcB : c ∈ B := by
      have hceq : c = b + (a1 - a2) := by
        have : b + a1 = c + a2 := hba1.trans hca2.symm
        calc c = (c + a2) - a2 := (add_sub_cancel_right c a2).symm
          _ = (b + a1) - a2 := by rw [← this]
          _ = b + (a1 - a2) := add_sub_assoc b a1 a2
      rw [hceq]
      exact B.add_mem hb.1 (hAB (A.sub_mem ha1 ha2))
    exact Submodule.mem_sup.mpr ⟨c, ⟨hcB, hc.2⟩, a2, ha2, hca2⟩
  · -- Surjectivity of π
    intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective K3 q
    refine ⟨Submodule.Quotient.mk ⟨y.1, Submodule.mem_sup_left y.2⟩, rfl⟩
  · -- range i = ker π
    ext q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K2 q
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨q1, hq1⟩
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective K1 q1
      rw [← hq1]
      change Submodule.Quotient.mk (Submodule.inclusion hU23 (Submodule.inclusion hU12 y)) = (0 : U3 ⧸ K3)
      rw [Submodule.Quotient.mk_eq_zero]
      change (y : M) ∈ B ⊓ A.comap d ⊔ C ⊓ C.map d
      have hy1 : (y : M) ∈ B ⊓ A.comap d := (sup_le le_rfl (le_inf hAB hAd)) y.2
      exact Submodule.mem_sup_left hy1
    · intro hker
      change Submodule.Quotient.mk (Submodule.inclusion hU23 x) = (0 : U3 ⧸ K3) at hker
      rw [Submodule.Quotient.mk_eq_zero] at hker
      obtain ⟨b, hb, c, hc, hbc⟩ := Submodule.mem_sup.mp hker
      refine ⟨Submodule.Quotient.mk ⟨b, Submodule.mem_sup_left hb⟩, ?_⟩
      change Submodule.Quotient.mk (Submodule.inclusion hU12 ⟨b, Submodule.mem_sup_left hb⟩) =
        Submodule.Quotient.mk x
      rw [Submodule.Quotient.eq]
      change b - (x : M) ∈ C ⊓ C.map d ⊔ A
      have hdiff : b - (x : M) = -c := by
        change b + c = (x : M) at hbc
        rw [← hbc, sub_add_eq_sub_sub, sub_self, zero_sub]
      rw [hdiff]
      exact Submodule.mem_sup_left ((C ⊓ C.map d).neg_mem hc)

end OMA.P_mo_181221_R1_H2

theorem OMA.solution : OMA.R_mo_181221_R1.H2 :=
  OMA.P_mo_181221_R1_H2.main
