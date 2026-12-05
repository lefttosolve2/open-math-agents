import OMAStatements.S_mo_352607

namespace OMA.P_mo_352607

open OMA.S_mo_352607 CategoryTheory CategoryTheory.Limits Opposite

theorem solution : type_of% @OMA.S_mo_352607.main := by
  intro J _ hneJ hretract F _ x
  -- Define the AddSubgroup S of coend F consisting of single-summand images!
  let S : AddSubgroup ↥(coend F) :=
    { carrier := {z : ↥(coend F) | ∃ (j : J) (y : (F.obj (op j)).obj j), coend.ι F j y = z}
      zero_mem' := by
        obtain ⟨j₀⟩ := hneJ
        exact ⟨j₀, 0, map_zero (coend.ι F j₀).hom⟩
      add_mem' := by
        rintro _ _ ⟨i, y₁, rfl⟩ ⟨j, y₂, rfl⟩
        obtain ⟨k, ⟨s₁, r₁, hsr₁⟩, ⟨s₂, r₂, hsr₂⟩⟩ := hretract i j
        -- Push y₁ from i to k and y₂ from j to k using coend.condition!
        have hpush : ∀ {a b : J} (s : a ⟶ b) (r : b ⟶ a), s ≫ r = 𝟙 a →
            ∀ y : (F.obj (op a)).obj a,
              ∃ z : (F.obj (op b)).obj b, coend.ι F b z = coend.ι F a y := by
          intro a b s r hsr y
          let w : (F.obj (op b)).obj a := ((F.map r.op).app a) y
          let z : (F.obj (op b)).obj b := ((F.obj (op b)).map s) w
          refine ⟨z, ?_⟩
          have hcond := congrArg (fun f : (F.obj (op b)).obj a ⟶ coend F => f w)
            (coend.condition F s)
          -- hcond : ((F.map s.op).app a ≫ coend.ι F a) w = ((F.obj (op b)).map s ≫ coend.ι F b) w
          have hlhs : ((F.map s.op).app a) w = y := by
            dsimp only [w]
            have hcomp : (F.map r.op).app a ≫ (F.map s.op).app a = 𝟙 ((F.obj (op a)).obj a) := by
              rw [← NatTrans.comp_app, ← F.map_comp, ← op_comp, hsr, op_id, F.map_id]
              rfl
            exact congrArg (fun f : (F.obj (op a)).obj a ⟶ (F.obj (op a)).obj a => f y) hcomp
          simpa [z, hlhs] using hcond.symm
        obtain ⟨z₁, hz₁⟩ := hpush s₁ r₁ hsr₁ y₁
        obtain ⟨z₂, hz₂⟩ := hpush s₂ r₂ hsr₂ y₂
        refine ⟨k, z₁ + z₂, ?_⟩
        rw [map_add, hz₁, hz₂]
      neg_mem' := by
        rintro _ ⟨j, y, rfl⟩
        exact ⟨j, -y, map_neg (coend.ι F j).hom y⟩ }
  -- Quotient coend F ⧸ S: both quotient map and zero map agree on every coend.ι F j!
  let Q : AddCommGrpCat := AddCommGrpCat.of (↥(coend F) ⧸ S)
  let q : coend F ⟶ Q := AddCommGrpCat.ofHom (QuotientAddGroup.mk' S)
  have hq0 : q = 0 := by
    apply coend.hom_ext
    intro j
    ext y
    change QuotientAddGroup.mk (s := S) (coend.ι F j y) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨j, y, rfl⟩
  have hx0 : q x = 0 := congrArg (fun f : coend F ⟶ Q => f x) hq0
  change QuotientAddGroup.mk (s := S) x = 0 at hx0
  exact (QuotientAddGroup.eq_zero_iff x).mp hx0

end OMA.P_mo_352607

theorem OMA.solution : type_of% @OMA.S_mo_352607.main :=
  OMA.P_mo_352607.solution
