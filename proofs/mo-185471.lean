import OMAStatements.S_mo_185471
import Mathlib.Analysis.CStarAlgebra.Classes

open OMA.S_mo_185471

namespace OMA.P_mo_185471

universe u
variable {A B C : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra C]

theorem hext {f g : CStarHom A B} (h : ∀ x, f.toHom x = g.toHom x) : f = g := by
  cases f
  cases g
  congr
  ext x
  exact h x

noncomputable def fp : CStarHom (A × B) A := ⟨NonUnitalStarAlgHom.fst ℂ A B, continuous_fst⟩
noncomputable def sp : CStarHom (A × B) B := ⟨NonUnitalStarAlgHom.snd ℂ A B, continuous_snd⟩
noncomputable def li : CStarHom A (A × B) := ⟨NonUnitalStarAlgHom.inl ℂ A B, continuous_id.prodMk continuous_const⟩
noncomputable def ri : CStarHom B (A × B) := ⟨NonUnitalStarAlgHom.inr ℂ A B, continuous_const.prodMk continuous_id⟩
noncomputable def pair (f : CStarHom A B) (g : CStarHom A C) : CStarHom A (B × C) :=
  ⟨f.toHom.prod g.toHom, f.continuous_toFun.prodMk g.continuous_toFun⟩
noncomputable def splitL : ShortExactSeq A (A × B) B where
  iota := li
  pi := sp
  injective_iota := fun _ _ h => congrArg Prod.fst h
  surjective_pi := fun b => ⟨(0,b), rfl⟩
  exact := by
    rintro ⟨a,b⟩
    change b = 0 ↔ ∃ x, (x,0) = (a,b)
    simp [Prod.mk.injEq, eq_comm]
noncomputable def splitR : ShortExactSeq B (A × B) A where
  iota := ri
  pi := fp
  injective_iota := fun _ _ h => congrArg Prod.snd h
  surjective_pi := fun a => ⟨(a,0), rfl⟩
  exact := by
    rintro ⟨a,b⟩
    change a = 0 ↔ ∃ x, (0,x) = (a,b)
    simp [Prod.mk.injEq, eq_comm]

theorem split0 (K : CStarKTheory.{u}) (z : K.K0 (A × B)) :
    K.map0 (li : CStarHom A _) (K.map0 fp z) +
    K.map0 (ri : CStarHom B _) (K.map0 sp z) = z := by
  have hl : ∀ x : K.K0 A, K.map0 (fp : CStarHom (A × B) A) (K.map0 li x) = x := by
    intro x
    rw [← K.map0_comp, hext (f := (fp : CStarHom (A × B) A).comp li) (g := CStarHom.id A) (fun _ => rfl), K.map0_id]
  have hr : ∀ x : K.K0 B, K.map0 (sp : CStarHom (A × B) B) (K.map0 ri x) = x := by
    intro x
    rw [← K.map0_comp, hext (f := (sp : CStarHom (A × B) B).comp ri) (g := CStarHom.id B) (fun _ => rfl), K.map0_id]
  obtain ⟨x,hx⟩ := (K.exact_K0_mid (splitL (A := A) (B := B)) (z - K.map0 ri (K.map0 sp z))).mp (by
    change K.map0 sp (z - K.map0 ri (K.map0 sp z)) = 0
    rw [map_sub, hr, sub_self])
  change K.map0 li x = z - K.map0 ri (K.map0 sp z) at hx
  have hz := (K.exact_K0_mid (splitR (A := A) (B := B)) (K.map0 ri (K.map0 sp z))).mpr ⟨_, rfl⟩
  change K.map0 fp (K.map0 ri (K.map0 sp z)) = 0 at hz
  have h := congrArg (K.map0 (fp : CStarHom (A × B) A)) hx
  rw [hl, map_sub, hz, sub_zero] at h
  rw [← h, hx, sub_add_cancel]

theorem split1 (K : CStarKTheory.{u}) (z : K.K1 (A × B)) :
    K.map1 (li : CStarHom A _) (K.map1 fp z) +
    K.map1 (ri : CStarHom B _) (K.map1 sp z) = z := by
  have hl : ∀ x : K.K1 A, K.map1 (fp : CStarHom (A × B) A) (K.map1 li x) = x := by
    intro x
    rw [← K.map1_comp, hext (f := (fp : CStarHom (A × B) A).comp li) (g := CStarHom.id A) (fun _ => rfl), K.map1_id]
  have hr : ∀ x : K.K1 B, K.map1 (sp : CStarHom (A × B) B) (K.map1 ri x) = x := by
    intro x
    rw [← K.map1_comp, hext (f := (sp : CStarHom (A × B) B).comp ri) (g := CStarHom.id B) (fun _ => rfl), K.map1_id]
  obtain ⟨x,hx⟩ := (K.exact_K1_mid (splitL (A := A) (B := B)) (z - K.map1 ri (K.map1 sp z))).mp (by
    change K.map1 sp (z - K.map1 ri (K.map1 sp z)) = 0
    rw [map_sub, hr, sub_self])
  change K.map1 li x = z - K.map1 ri (K.map1 sp z) at hx
  have hz := (K.exact_K1_mid (splitR (A := A) (B := B)) (K.map1 ri (K.map1 sp z))).mpr ⟨_, rfl⟩
  change K.map1 fp (K.map1 ri (K.map1 sp z)) = 0 at hz
  have h := congrArg (K.map1 (fp : CStarHom (A × B) A)) hx
  rw [hl, map_sub, hz, sub_zero] at h
  rw [← h, hx, sub_add_cancel]

variable (G : Grid3x3.{u})

noncomputable def f : CStarHom (G.A11 × (G.A20 × G.A02)) (G.A21 × G.A12) :=
  (pair G.V1.pi G.H1.pi).comp fp
noncomputable def g : CStarHom (G.A11 × (G.A20 × G.A02)) (G.A21 × G.A12) :=
  (pair (G.H2.iota.comp fp) (G.V2.iota.comp sp)).comp sp
noncomputable def ker : NonUnitalStarSubalgebra ℂ (G.A11 × (G.A20 × G.A02)) :=
  NonUnitalStarAlgHom.equalizer (f G).toHom (g G).toHom
noncomputable instance : NonUnitalCStarAlgebra (ker G) :=
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra _ (h_closed :=
    isClosed_eq (f G).continuous_toFun (g G).continuous_toFun)
noncomputable def incl : CStarHom (ker G) (G.A11 × (G.A20 × G.A02)) :=
  ⟨NonUnitalStarSubalgebraClass.subtype _, continuous_subtype_val⟩
noncomputable def j : CStarHom (ker G) G.A11 := fp.comp (incl G)
noncomputable def p : CStarHom (ker G) (G.A20 × G.A02) := sp.comp (incl G)
theorem memL (x : ker G) : G.V1.pi.toHom x.val.1 = G.H2.iota.toHom x.val.2.1 :=
  congrArg Prod.fst x.property
theorem memR (x : ker G) : G.H1.pi.toHom x.val.1 = G.V2.iota.toHom x.val.2.2 :=
  congrArg Prod.snd x.property
theorem zero_comp {I M Q : Type u} [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra M]
    [NonUnitalCStarAlgebra Q] (E : ShortExactSeq I M Q) (a : I) :
    E.pi.toHom (E.iota.toHom a) = 0 := (E.exact _).mpr ⟨a,rfl⟩
noncomputable def into (h : CStarHom A (G.A11 × (G.A20 × G.A02)))
    (hh : ∀ a, h.toHom a ∈ ker G) : CStarHom A (ker G) :=
  ⟨NonUnitalStarAlgHom.codRestrict h.toHom _ hh, h.continuous_toFun.subtype_mk hh⟩
noncomputable def l : CStarHom G.A10 (ker G) :=
  into G (pair G.H1.iota (li.comp G.V0.pi)) (by
    intro a
    change (G.V1.pi.toHom (G.H1.iota.toHom a), G.H1.pi.toHom (G.H1.iota.toHom a)) =
      (G.H2.iota.toHom (G.V0.pi.toHom a), G.V2.iota.toHom 0)
    rw [G.comm_10, zero_comp, map_zero])
noncomputable def r : CStarHom G.A01 (ker G) :=
  into G (pair G.V1.iota (ri.comp G.H0.pi)) (by
    intro a
    change (G.V1.pi.toHom (G.V1.iota.toHom a), G.H1.pi.toHom (G.V1.iota.toHom a)) =
      (G.H2.iota.toHom 0, G.V2.iota.toHom (G.H0.pi.toHom a))
    rw [← G.comm_01, zero_comp, map_zero])
noncomputable def q : CStarHom G.A11 G.A22 := G.H2.pi.comp G.V1.pi
noncomputable def E : ShortExactSeq (ker G) G.A11 G.A22 where
  iota := j G
  pi := q G
  injective_iota := by
    intro x y h
    change x.val.1 = y.val.1 at h
    apply Subtype.ext
    exact Prod.ext h (Prod.ext (G.H2.injective_iota (by rw [← memL, ← memL, h])) (G.V2.injective_iota (by rw [← memR, ← memR, h])))
  surjective_pi := G.H2.surjective_pi.comp G.V1.surjective_pi
  exact := by
    intro a
    change G.H2.pi.toHom (G.V1.pi.toHom a) = 0 ↔ ∃ x : ker G, x.val.1 = a
    constructor
    · intro h
      obtain ⟨b,hb⟩ := (G.H2.exact _).mp h
      obtain ⟨c,hc⟩ := (G.V2.exact _).mp (by rw [← G.comm_11]; exact h)
      exact ⟨⟨(a,b,c), Prod.ext hb.symm hc.symm⟩,rfl⟩
    · rintro ⟨x,rfl⟩
      rw [memL, zero_comp]
noncomputable def D : ShortExactSeq G.A00 (ker G) (G.A20 × G.A02) where
  iota := (l G).comp G.V0.iota
  pi := p G
  injective_iota := by
    intro x y h
    apply G.V0.injective_iota
    apply G.H1.injective_iota
    exact congrArg (fun z : ker G => z.val.1) h
  surjective_pi := by
    rintro ⟨b,c⟩
    obtain ⟨a,ha⟩ := G.V0.surjective_pi b
    obtain ⟨d,hd⟩ := G.H0.surjective_pi c
    refine ⟨(l G).toHom a + (r G).toHom d, ?_⟩
    change (G.V0.pi.toHom a + 0, 0 + G.H0.pi.toHom d) = (b,c)
    simp [ha,hd]
  exact := by
    intro x
    change x.val.2 = 0 ↔ ∃ a, (l G).toHom (G.V0.iota.toHom a) = x
    constructor
    · intro h
      have h1 : G.H1.pi.toHom x.val.1 = 0 := by rw [memR, h]; simp
      obtain ⟨b,hb⟩ := (G.H1.exact _).mp h1
      have h2 : G.V0.pi.toHom b = 0 := by
        apply G.H2.injective_iota
        rw [G.comm_10, hb, memL, h]
        simp
      obtain ⟨a,ha⟩ := (G.V0.exact _).mp h2
      refine ⟨a, Subtype.ext (Prod.ext ?_ ?_)⟩
      · change G.H1.iota.toHom (G.V0.iota.toHom a) = x.val.1
        rw [ha,hb]
      · change (G.V0.pi.toHom (G.V0.iota.toHom a), 0) = x.val.2
        rw [zero_comp,h]
        rfl
    · rintro ⟨a,rfl⟩
      change (G.V0.pi.toHom (G.V0.iota.toHom a), (0 : G.A02)) = 0
      rw [zero_comp]
      rfl

noncomputable def EH : SESMorphism (E G) G.H2 :=
  ⟨fp.comp (p G), G.V1.pi, CStarHom.id _, memL G, fun _ => rfl⟩
noncomputable def EV : SESMorphism (E G) G.V2 :=
  ⟨sp.comp (p G), G.H1.pi, CStarHom.id _, memR G, G.comm_11⟩
noncomputable def DV : SESMorphism G.V0 (D G) :=
  ⟨CStarHom.id _, l G, li, fun _ => rfl, fun _ => rfl⟩
noncomputable def DH : SESMorphism G.H0 (D G) :=
  ⟨CStarHom.id _, r G, ri, (fun a => Subtype.ext (Prod.ext (G.comm_00 a) (by change (0, G.H0.pi.toHom (G.H0.iota.toHom a)) = (G.V0.pi.toHom (G.V0.iota.toHom a), 0); rw [zero_comp, zero_comp]))), fun _ => rfl⟩

end OMA.P_mo_185471

open OMA.P_mo_185471

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_185471.main := by
  intro K G
  constructor
  · intro x
    let y := K.delta1 (E G) x
    let z := K.map0 (p G) y
    have hL := K.delta1_natural (EH G) x
    have hR := K.delta1_natural (EV G) x
    change K.map0 (fp.comp (p G)) y = K.delta1 G.H2 (K.map1 (CStarHom.id _) x) at hL
    change K.map0 (sp.comp (p G)) y = K.delta1 G.V2 (K.map1 (CStarHom.id _) x) at hR
    rw [K.map0_comp, K.map1_id] at hL hR
    have hv := K.delta0_natural (DV G) (K.map0 fp z)
    have hh := K.delta0_natural (DH G) (K.map0 sp z)
    change K.map1 (CStarHom.id _) (K.delta0 G.V0 (K.map0 fp z)) = K.delta0 (D G) (K.map0 li (K.map0 fp z)) at hv
    change K.map1 (CStarHom.id _) (K.delta0 G.H0 (K.map0 sp z)) = K.delta0 (D G) (K.map0 ri (K.map0 sp z)) at hh
    rw [K.map1_id] at hv hh
    have h0 : K.delta0 (D G) z = 0 := (K.exact_K0_right (D G) z).mpr ⟨y,rfl⟩
    have h := congrArg (K.delta0 (D G)) (split0 K z)
    rw [map_add, ← hv, ← hh, h0] at h
    change K.map0 fp z = _ at hL
    change K.map0 sp z = _ at hR
    rw [hL,hR] at h
    exact eq_neg_of_add_eq_zero_left h
  · intro x
    let y := K.delta0 (E G) x
    let z := K.map1 (p G) y
    have hL := K.delta0_natural (EH G) x
    have hR := K.delta0_natural (EV G) x
    change K.map1 (fp.comp (p G)) y = K.delta0 G.H2 (K.map0 (CStarHom.id _) x) at hL
    change K.map1 (sp.comp (p G)) y = K.delta0 G.V2 (K.map0 (CStarHom.id _) x) at hR
    rw [K.map1_comp, K.map0_id] at hL hR
    have hv := K.delta1_natural (DV G) (K.map1 fp z)
    have hh := K.delta1_natural (DH G) (K.map1 sp z)
    change K.map0 (CStarHom.id _) (K.delta1 G.V0 (K.map1 fp z)) = K.delta1 (D G) (K.map1 li (K.map1 fp z)) at hv
    change K.map0 (CStarHom.id _) (K.delta1 G.H0 (K.map1 sp z)) = K.delta1 (D G) (K.map1 ri (K.map1 sp z)) at hh
    rw [K.map0_id] at hv hh
    have h0 : K.delta1 (D G) z = 0 := (K.exact_K1_right (D G) z).mpr ⟨y,rfl⟩
    have h := congrArg (K.delta1 (D G)) (split1 K z)
    rw [map_add, ← hv, ← hh, h0] at h
    change K.map1 fp z = _ at hL
    change K.map1 sp z = _ at hR
    rw [hL,hR] at h
    exact eq_neg_of_add_eq_zero_left h
