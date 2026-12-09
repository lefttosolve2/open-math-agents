import OMAStatements.S_mo_268968

namespace OMA.P_mo_268968

open OMA.S_mo_268968

/-! ### 1. Groupoid & Quotient Helpers (Pure Constructive, Zero `Classical.choice`) -/

private theorem gpd_quot_exact {G : PtGpd} {x y : G.Obj}
    (h : Quot.mk (GpdConn G) x = Quot.mk (GpdConn G) y) : GpdConn G x y := by
  let P : pi0 G → Prop := Quot.lift (fun z => GpdConn G x z) (by
    intro a b ⟨f⟩
    apply propext
    exact ⟨fun ⟨g⟩ => ⟨G.comp f g⟩, fun ⟨g⟩ => ⟨G.comp (G.inv f) g⟩⟩)
  have hP : P (Quot.mk (GpdConn G) x) = P (Quot.mk (GpdConn G) y) := congrArg P h
  exact hP.mp ⟨G.id x⟩

private theorem gpd_inv_id {G : PtGpd} (x : G.Obj) : G.inv (G.id x) = G.id x := by
  calc
    G.inv (G.id x) = G.comp (G.inv (G.id x)) (G.id x) := (G.comp_id _).symm
    _ = G.id x := G.inv_comp (G.id x)

private theorem gpd_inv_comp_eq {G : PtGpd} {x y z : G.Obj}
    (g : G.Hom y z) (f : G.Hom x y) :
    G.inv (G.comp g f) = G.comp (G.inv f) (G.inv g) := by
  calc
    G.inv (G.comp g f)
        = G.comp (G.inv (G.comp g f)) (G.id z) := (G.comp_id _).symm
    _ = G.comp (G.inv (G.comp g f)) (G.comp g (G.inv g)) := by rw [G.comp_inv]
    _ = G.comp (G.inv (G.comp g f)) (G.comp g (G.comp (G.id y) (G.inv g))) := by rw [G.id_comp]
    _ = G.comp (G.inv (G.comp g f)) (G.comp g (G.comp (G.comp f (G.inv f)) (G.inv g))) := by rw [G.comp_inv]
    _ = G.comp (G.inv (G.comp g f)) (G.comp g (G.comp f (G.comp (G.inv f) (G.inv g)))) := by
          rw [G.comp_assoc]
    _ = G.comp (G.inv (G.comp g f)) (G.comp (G.comp g f) (G.comp (G.inv f) (G.inv g))) := by
          rw [G.comp_assoc g f]
    _ = G.comp (G.comp (G.inv (G.comp g f)) (G.comp g f)) (G.comp (G.inv f) (G.inv g)) :=
          (G.comp_assoc _ _ _).symm
    _ = G.comp (G.inv f) (G.inv g) := by rw [G.inv_comp, G.id_comp]

private theorem pi1Map_hofibProj_eq {G H : PtGpd} (F : PtFunctor G H) (h : pi1 (hofib F)) :
    pi1Map (hofibProj F) h = h.1 := by
  dsimp only [pi1, pi1Map, hofib, hofibProj] at h ⊢
  rw [G.id_comp, gpd_inv_id, G.comp_id]

private theorem cancel_loop_aux {G H : PtGpd} (F : PtFunctor G H) {x : G.Obj}
    (α : H.Hom (F.obj x) H.pt) (g : G.Hom x G.pt) :
    H.comp (H.comp (H.comp α (H.comp (H.inv (F.map g)) (H.inv F.map_pt))) F.map_pt) (F.map g) = α := by
  calc
    H.comp (H.comp (H.comp α (H.comp (H.inv (F.map g)) (H.inv F.map_pt))) F.map_pt) (F.map g)
        = H.comp (H.comp α (H.comp (H.inv (F.map g)) (H.comp (H.inv F.map_pt) F.map_pt))) (F.map g) := by
          rw [H.comp_assoc α, H.comp_assoc (H.inv (F.map g))]
    _ = H.comp (H.comp α (H.inv (F.map g))) (F.map g) := by
          rw [H.inv_comp, H.comp_id]
    _ = H.comp α (H.comp (H.inv (F.map g)) (F.map g)) := H.comp_assoc _ _ _
    _ = α := by rw [H.inv_comp, H.comp_id]

/-! ### 2. Part (1): Vitale 6-Term Exact Sequence for `hofib F → G → H` -/

private theorem hofib_exact_seq {G H : PtGpd} (F : PtFunctor G H) :
    Function.Injective (pi1Map (hofibProj F)) ∧
    (∀ g : pi1 G, (∃ h : pi1 (hofib F), pi1Map (hofibProj F) h = g) ↔ pi1Map F g = H.id H.pt) ∧
    (∀ γ : pi1 H, connectingMap F γ = pi0Pt (hofib F) ↔ ∃ g : pi1 G, pi1Map F g = γ) ∧
    (∀ z : pi0 (hofib F), pi0Map (hofibProj F) z = pi0Pt G ↔ ∃ γ : pi1 H, connectingMap F γ = z) ∧
    (∀ c : pi0 G, pi0Map F c = pi0Pt H ↔ ∃ z : pi0 (hofib F), pi0Map (hofibProj F) z = c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h₁ h₂ heq
    rw [pi1Map_hofibProj_eq, pi1Map_hofibProj_eq] at heq
    exact Subtype.ext heq
  · intro g
    constructor
    · rintro ⟨h, hh⟩
      rw [pi1Map_hofibProj_eq] at hh
      subst hh
      dsimp only [pi1, hofib] at h
      dsimp only [pi1Map]
      rw [h.2, H.comp_inv]
    · intro hg
      have hcomm : H.comp F.map_pt (F.map g) = F.map_pt := by
        calc
          H.comp F.map_pt (F.map g)
              = H.comp (H.comp F.map_pt (F.map g)) (H.id _) := (H.comp_id _).symm
          _ = H.comp (H.comp F.map_pt (F.map g)) (H.comp (H.inv F.map_pt) F.map_pt) := by
                rw [H.inv_comp]
          _ = H.comp (pi1Map F g) F.map_pt := (H.comp_assoc _ _ _).symm
          _ = H.comp (H.id H.pt) F.map_pt := by rw [hg]
          _ = F.map_pt := H.id_comp _
      exact ⟨⟨g, hcomm⟩, pi1Map_hofibProj_eq F ⟨g, hcomm⟩⟩
  · intro γ
    constructor
    · intro hEq
      rcases gpd_quot_exact hEq with ⟨⟨g, hg⟩⟩
      dsimp only [hofib] at g hg
      dsimp only [pi1] at γ
      refine ⟨g, ?_⟩
      dsimp only [pi1Map]
      rw [hg, H.comp_assoc, H.comp_inv, H.comp_id]
    · rintro ⟨g, hg⟩
      have hcomm : H.comp F.map_pt (F.map g) = H.comp γ F.map_pt := by
        calc
          H.comp F.map_pt (F.map g)
              = H.comp (H.comp F.map_pt (F.map g)) (H.id _) := (H.comp_id _).symm
          _ = H.comp (H.comp F.map_pt (F.map g)) (H.comp (H.inv F.map_pt) F.map_pt) := by
                rw [H.inv_comp]
          _ = H.comp (pi1Map F g) F.map_pt := (H.comp_assoc _ _ _).symm
          _ = H.comp γ F.map_pt := by rw [hg]
      exact Quot.sound ⟨⟨g, hcomm⟩⟩
  · intro z
    refine Quot.ind (β := fun z =>
      pi0Map (hofibProj F) z = pi0Pt G ↔ ∃ γ : pi1 H, connectingMap F γ = z) (fun a => ?_) z
    rcases a with ⟨x, α⟩
    constructor
    · intro hEq
      rcases gpd_quot_exact hEq with ⟨g⟩
      let γ : pi1 H := H.comp α (H.comp (H.inv (F.map g)) (H.inv F.map_pt))
      refine ⟨γ, ?_⟩
      exact (Quot.sound ⟨⟨g, cancel_loop_aux F α g⟩⟩).symm
    · rintro ⟨γ, hγ⟩
      have hmap := congrArg (pi0Map (hofibProj F)) hγ
      exact hmap.symm
  · intro c
    refine Quot.ind (β := fun c =>
      pi0Map F c = pi0Pt H ↔ ∃ z : pi0 (hofib F), pi0Map (hofibProj F) z = c) (fun x => ?_) c
    constructor
    · intro hEq
      rcases gpd_quot_exact hEq with ⟨α⟩
      exact ⟨Quot.mk (GpdConn (hofib F)) ⟨x, α⟩, rfl⟩
    · rintro ⟨z, hz⟩
      have h1 : pi0Map F (pi0Map (hofibProj F) z) = pi0Map F (Quot.mk (GpdConn G) x) :=
        congrArg (pi0Map F) hz
      rw [← h1]
      refine Quot.ind (β := fun z => pi0Map F (pi0Map (hofibProj F) z) = pi0Pt H) (fun a => ?_) z
      exact Quot.sound ⟨a.2⟩

/-! ### 3. Part (2): Iterated Homotopy Fiber Equals `Ω¹ H` -/

private def iterToLoopFun {G H : PtGpd} (F : PtFunctor G H)
    (w : (hofib (hofibProj F)).Obj) : pi1 H :=
  H.comp w.1.2 (H.comp (H.inv (F.map w.2)) (H.inv F.map_pt))

private theorem iterToLoop_respect {G H : PtGpd} (F : PtFunctor G H) :
    ∀ a b : (hofib (hofibProj F)).Obj,
      GpdConn (hofib (hofibProj F)) a b → iterToLoopFun F a = iterToLoopFun F b := by
  rintro ⟨⟨x, α⟩, g⟩ ⟨⟨y, β⟩, h⟩ ⟨⟨⟨k, hkα⟩, hkg⟩⟩
  dsimp only [iterToLoopFun, hofib, hofibProj, pi1] at g h k hkα hkg ⊢
  have hFg : F.map g = H.comp (F.map h) (F.map k) := by
    rw [← hkg, F.map_comp]
  rw [← hkα, hFg, gpd_inv_comp_eq,
      H.comp_assoc β (F.map k), H.comp_assoc (H.inv (F.map k)),
      ← H.comp_assoc (F.map k) (H.inv (F.map k)),
      H.comp_inv, H.id_comp]

private def iterPi0Equiv {G H : PtGpd} (F : PtFunctor G H) :
    pi0 (hofib (hofibProj F)) ≃ pi1 H where
  toFun := Quot.lift (iterToLoopFun F) (iterToLoop_respect F)
  invFun := fun γ => Quot.mk (GpdConn (hofib (hofibProj F))) ⟨⟨G.pt, H.comp γ F.map_pt⟩, G.id G.pt⟩
  left_inv := by
    intro q
    refine Quot.ind (β := fun q =>
      Quot.mk (GpdConn (hofib (hofibProj F)))
        ⟨⟨G.pt, H.comp (Quot.lift (iterToLoopFun F) (iterToLoop_respect F) q) F.map_pt⟩, G.id G.pt⟩ = q)
      (fun w => ?_) q
    rcases w with ⟨⟨x, α⟩, g⟩
    dsimp only [hofib, hofibProj] at g
    exact (Quot.sound ⟨⟨⟨g, cancel_loop_aux F α g⟩, G.id_comp g⟩⟩).symm
  right_inv := by
    intro γ
    dsimp only [iterToLoopFun, pi1] at γ ⊢
    rw [F.map_id, gpd_inv_id, H.id_comp, H.comp_assoc, H.comp_inv, H.comp_id]

private def iterPi1Equiv {G H : PtGpd} (F : PtFunctor G H) :
    pi1 (hofib (hofibProj F)) ≃ Unit where
  toFun := fun _ => ()
  invFun := fun _ => (hofib (hofibProj F)).id (hofib (hofibProj F)).pt
  left_inv := by
    rintro ⟨⟨k, hk1⟩, hk2⟩
    apply Subtype.ext
    apply Subtype.ext
    dsimp only [hofib, hofibProj] at k hk1 hk2 ⊢
    rw [G.id_comp] at hk2
    exact hk2.symm
  right_inv := fun ⟨⟩ => rfl

/-! ### 4. Part (3): Concrete Positive Witness `0 → B(ℤ/2ℤ)` -/

private def zeroToBZ2_pi0Equiv : pi0 (hofib zeroToBZ2) ≃ Bool where
  toFun := Quot.lift (fun a => a.2) (by
    rintro ⟨⟨⟩, b₁⟩ ⟨⟨⟩, b₂⟩ ⟨⟨⟨⟩, hb⟩⟩
    exact (Bool.xor_false b₂).symm.trans hb |>.symm)
  invFun := fun b => Quot.mk (GpdConn (hofib zeroToBZ2)) ⟨(), b⟩
  left_inv := by
    intro q
    refine Quot.ind (β := fun q =>
      Quot.mk (GpdConn (hofib zeroToBZ2))
        ⟨(), Quot.lift (fun a => a.2) _ q⟩ = q)
      (fun ⟨⟨⟩, b⟩ => rfl) q
  right_inv := fun _ => rfl

private def zeroToBZ2_pi1Equiv : pi1 (hofib zeroToBZ2) ≃ Unit where
  toFun := fun _ => ()
  invFun := fun _ => (hofib zeroToBZ2).id (hofib zeroToBZ2).pt
  left_inv := by
    rintro ⟨⟨⟩, _⟩
    apply Subtype.ext
    rfl
  right_inv := fun ⟨⟩ => rfl

/-! ### 5. Part (4): Sharp Negative Obstruction (`IsEmpty HypotheticalOmega2Fiber`) -/

private theorem no_omega2_fiber : IsEmpty HypotheticalOmega2Fiber := by
  refine ⟨fun H => ?_⟩
  let f := H.starToBZ2
  let e := H.fibProj f
  rcases H.bz2_pi1_nontriv with ⟨γ, hγ⟩
  let z₁ : H.pi0 (H.fib f) := H.boundary f γ
  have hz₁ : z₁ ≠ H.pt0 (H.fib f) := by
    intro heq
    rcases (H.exact_pi1Y f γ).mp heq with ⟨g, hg⟩
    have hg0 : g = H.pt1 H.star := H.star_pi1_sub g (H.pt1 H.star)
    rw [hg0, H.pi1Map_pt f] at hg
    exact hγ hg.symm
  rcases (H.exact_pi0X e z₁).mp (H.star_pi0_sub _ _) with ⟨w₁, hw₁⟩
  rcases (H.exact_pi0X e (H.pt0 (H.fib f))).mp (H.star_pi0_sub _ _) with ⟨w₀, hw₀⟩
  rcases H.omega2_shift f with ⟨eqv⟩
  have hwEq : w₁ = w₀ := eqv.injective (H.bz2_pi2_sub (eqv w₁) (eqv w₀))
  rw [hwEq, hw₀] at hw₁
  exact hz₁ hw₁.symm

end OMA.P_mo_268968

/-! ### Final Solution Binding -/

theorem OMA.solution : type_of% @OMA.S_mo_268968.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G H F
    exact OMA.P_mo_268968.hofib_exact_seq F
  · intro G H F
    exact ⟨⟨OMA.P_mo_268968.iterPi0Equiv F⟩, ⟨OMA.P_mo_268968.iterPi1Equiv F⟩⟩
  · exact ⟨⟨OMA.P_mo_268968.zeroToBZ2_pi0Equiv⟩,
      ⟨OMA.P_mo_268968.zeroToBZ2_pi1Equiv⟩,
      ⟨OMA.P_mo_268968.iterPi0Equiv OMA.S_mo_268968.zeroToBZ2⟩⟩
  · exact OMA.P_mo_268968.no_omega2_fiber
