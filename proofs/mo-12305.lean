import OMAStatements.S_mo_12305

open OMA.S_mo_12305
open CategoryTheory

namespace OMA

variable {G : Type*} [Group G] [TopologicalSpace G]

private theorem avg_fixed (H : OpenSubgroup G) (B : TopRep ℤ G) (b : B)
    [Fintype (G ⧸ H.toSubgroup)] (hb : Fixed H.toSubgroup B b) :
    Fixed ⊤ B (∑ c : G ⧸ H.toSubgroup, B.ρ c.out b) := by
  classical
  intro g _
  rw [map_sum]
  let e : Equiv.Perm (G ⧸ H.toSubgroup) := MulAction.toPerm g
  calc
    (∑ c : G ⧸ H.toSubgroup, B.ρ g (B.ρ c.out b)) =
        ∑ c : G ⧸ H.toSubgroup, B.ρ (e c).out b := by
      apply Finset.sum_congr rfl
      intro c _
      have hmk : (QuotientGroup.mk (g * c.out) : G ⧸ H.toSubgroup) =
          QuotientGroup.mk (e c).out := by
        rw [QuotientGroup.out_eq']
        exact MulAction.Quotient.mk_smul_out H.toSubgroup g c
      have hmem := QuotientGroup.eq.mp hmk.symm
      have hmul : (e c).out * ((e c).out⁻¹ * (g * c.out)) = g * c.out := by simp
      rw [← mul_apply_eq_comp, ← map_mul, ← hmul, map_mul,
        mul_apply_eq_comp, hb _ hmem]
    _ = _ := Equiv.sum_comp e (fun c : G ⧸ H.toSubgroup => B.ρ c.out b)

private theorem index_boundary [IsTopologicalGroup G] [CompactSpace G] (H : OpenSubgroup G) {B C : TopRep ℤ G} (d : B ⟶ C)
    (b : B) (z : C) (hb : Fixed H.toSubgroup B b) (hz : Fixed ⊤ C z)
    (hbd : d.hom b = z) :
    ∃ b' : B, Fixed ⊤ B b' ∧ d.hom b' = H.toSubgroup.index • z := by
  classical
  let : Fintype (G ⧸ H.toSubgroup) := Fintype.ofFinite _
  refine ⟨∑ c : G ⧸ H.toSubgroup, B.ρ c.out b, avg_fixed H B b hb, ?_⟩
  rw [map_sum]
  calc
    (∑ c : G ⧸ H.toSubgroup, d.hom (B.ρ c.out b)) =
        ∑ _ : G ⧸ H.toSubgroup, z := by
      apply Finset.sum_congr rfl
      intro c _
      let : Module ℤ B := B.hV2
      let : Module ℤ C := C.hV2
      have h := d.hom.isIntertwining c.out b
      rw [hbd] at h
      exact h.trans (hz _ (Subgroup.mem_top _))
    _ = H.toSubgroup.index • z := by
      rw [Finset.sum_const, Finset.card_univ, Subgroup.index, Nat.card_eq_fintype_card]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_12305.main := by
  intro G _ _ _ _ _ _ A _ _ H K hcop n hH hK
  cases n with
  | zero =>
    exact fun a ha => hH a fun g _ => ha g (Subgroup.mem_top g)
  | succ n =>
    intro z hz hdz
    obtain ⟨bH, hbH, hdH⟩ := hH z (fun g _ => hz g (Subgroup.mem_top g)) hdz
    obtain ⟨bK, hbK, hdK⟩ := hK z (fun g _ => hz g (Subgroup.mem_top g)) hdz
    obtain ⟨cH, hcH, hdcH⟩ := index_boundary H (TopRep.d A (n + 1)) bH z hbH hz hdH
    obtain ⟨cK, hcK, hdcK⟩ := index_boundary K (TopRep.d A (n + 1)) bK z hbK hz hdK
    let a := H.toSubgroup.index.gcdA K.toSubgroup.index
    let b := H.toSubgroup.index.gcdB K.toSubgroup.index
    have hab : (1 : ℤ) = (H.toSubgroup.index : ℤ) * a + (K.toSubgroup.index : ℤ) * b := by
      simpa only [hcop.gcd_eq_one, Nat.cast_one] using
        (Nat.gcd_eq_gcd_ab H.toSubgroup.index K.toSubgroup.index)
    refine ⟨a • cH + b • cK, ?_, ?_⟩
    · intro g hg
      rw [map_add, map_zsmul, map_zsmul, hcH g hg, hcK g hg]
    · rw [map_add, map_zsmul, map_zsmul, hdcH, hdcK, ← natCast_zsmul z H.toSubgroup.index,
        ← natCast_zsmul z K.toSubgroup.index, smul_smul, smul_smul, mul_comm a, mul_comm b, ← add_smul,
        ← hab, one_smul]
