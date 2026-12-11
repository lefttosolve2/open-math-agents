import OMAReductions.R_mo_181221_R1

namespace OMA.P_mo_181221_R1_H1

theorem main : OMA.R_mo_181221_R1.H1 := by
  intro R _ M _ _ A B C Z D hAB hBC hDZ
  let U1 : Submodule R M := B ⊓ Z ⊔ A
  let K1 : Submodule R U1 := (B ⊓ D ⊔ A).comap U1.subtype
  let U2 : Submodule R M := C ⊓ Z ⊔ A
  let K2 : Submodule R U2 := (C ⊓ D ⊔ A).comap U2.subtype
  let U3 : Submodule R M := C ⊓ Z ⊔ B
  let K3 : Submodule R U3 := (C ⊓ D ⊔ B).comap U3.subtype
  have hU12 : U1 ≤ U2 := sup_le_sup_right (inf_le_inf_right Z hBC) A
  have hU23 : U2 ≤ U3 := sup_le_sup_left hAB (C ⊓ Z)
  have hK12 : K1 ≤ K2.comap (Submodule.inclusion hU12) := by
    intro x hx
    change (x : M) ∈ C ⊓ D ⊔ A
    exact (sup_le_sup_right (inf_le_inf_right D hBC) A) hx
  have hK23 : K2 ≤ K3.comap (Submodule.inclusion hU23) := by
    intro x hx
    change (x : M) ∈ C ⊓ D ⊔ B
    exact (sup_le_sup_left hAB (C ⊓ D)) hx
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
    change (x : M) ∈ B ⊓ D ⊔ A
    have hx1 : (x : M) ∈ B ⊓ Z ⊔ A := x.2
    have hx2 : (x : M) ∈ C ⊓ D ⊔ A := hq
    obtain ⟨b, hb, a1, ha1, hba1⟩ := Submodule.mem_sup.mp hx1
    obtain ⟨c, hc, a2, ha2, hca2⟩ := Submodule.mem_sup.mp hx2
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
    obtain ⟨z, hz, b, hb, hzb⟩ := Submodule.mem_sup.mp y.2
    have hzU2 : z ∈ U2 := Submodule.mem_sup_left hz
    refine ⟨Submodule.Quotient.mk ⟨z, hzU2⟩, ?_⟩
    change Submodule.Quotient.mk (Submodule.inclusion hU23 ⟨z, hzU2⟩) = Submodule.Quotient.mk y
    rw [Submodule.Quotient.eq]
    change z - (y : M) ∈ C ⊓ D ⊔ B
    have hdiff : z - (y : M) = -b := by
      rw [← hzb, sub_add_eq_sub_sub, sub_self, zero_sub]
    rw [hdiff]
    exact Submodule.mem_sup_right (B.neg_mem hb)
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
      change (y : M) ∈ C ⊓ D ⊔ B
      have hyB : (y : M) ∈ B := (sup_le inf_le_left hAB) y.2
      exact Submodule.mem_sup_right hyB
    · intro hker
      change Submodule.Quotient.mk (Submodule.inclusion hU23 x) = (0 : U3 ⧸ K3) at hker
      rw [Submodule.Quotient.mk_eq_zero] at hker
      have hx2 : (x : M) ∈ C ⊓ Z ⊔ A := x.2
      have hx3 : (x : M) ∈ C ⊓ D ⊔ B := hker
      obtain ⟨z, hz, a, ha, hza⟩ := Submodule.mem_sup.mp hx2
      obtain ⟨d, hd, b, hb, hdb⟩ := Submodule.mem_sup.mp hx3
      have hzd : z - d ∈ B ⊓ Z := by
        refine ⟨?_, Z.sub_mem hz.2 (hDZ hd.2)⟩
        have heq : z - d = b - a := by
          have : z + a = d + b := hza.trans hdb.symm
          have h1 : z = d + b - a := eq_sub_of_add_eq this
          rw [h1, sub_right_comm, add_sub_cancel_left]
        rw [heq]
        exact B.sub_mem hb (hAB ha)
      have hyU1 : (z - d) + a ∈ U1 := Submodule.mem_sup.mpr ⟨z - d, hzd, a, ha, rfl⟩
      refine ⟨Submodule.Quotient.mk ⟨(z - d) + a, hyU1⟩, ?_⟩
      change Submodule.Quotient.mk (Submodule.inclusion hU12 ⟨(z - d) + a, hyU1⟩) =
        Submodule.Quotient.mk x
      rw [Submodule.Quotient.eq]
      change ((z - d) + a) - (x : M) ∈ C ⊓ D ⊔ A
      have hdiff : ((z - d) + a) - (x : M) = -d := by
        rw [← hza]
        calc (z - d) + a - (z + a) = (z + a - d) - (z + a) := by rw [sub_add_eq_add_sub]
          _ = -d := by rw [sub_right_comm, sub_self, zero_sub]
      rw [hdiff]
      exact Submodule.mem_sup_left ((C ⊓ D).neg_mem hd)

end OMA.P_mo_181221_R1_H1

theorem OMA.solution : OMA.R_mo_181221_R1.H1 :=
  OMA.P_mo_181221_R1_H1.main
