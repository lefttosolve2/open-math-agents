import OMAStatements.S_mo_385925
open OMA.S_mo_385925
namespace OMAAux_S_mo_385925

theorem main_aux : ∀ (k L : Type) [Field k] [LieRing L] [LieAlgebra k L],
    (∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = 0) →
    let D := commutators k L
    ∃ s : (L ⧸ D) →ₗ[k] L, ∃ e : L ≃ₗ[k] ((L ⧸ D) × D),
      (∀ q, D.mkQ (s q) = q) ∧
      (∀ x, (e x).1 = D.mkQ x) ∧
      ∀ x y, (e ⁅x, y⁆).1 = 0 ∧
        ((e ⁅x, y⁆).2 : L) = ⁅s (D.mkQ x), s (D.mkQ y)⁆  := by
  intro k L _ _ _ h2
  dsimp only
  set D := OMA.S_mo_385925.commutators k L with hD
  have hbr : ∀ x y : L, ⁅x, y⁆ ∈ D := fun x y =>
    Submodule.subset_span ⟨(x, y), rfl⟩
  have hcentral : ∀ d ∈ D, ∀ x : L, ⁅x, d⁆ = 0 := by
    intro d hd
    induction hd using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨⟨a, b⟩, rfl⟩ := hw
      exact fun x => h2 x a b
    | zero => simp
    | add u v _ _ hu hv => intro x; rw [lie_add, hu x, hv x, add_zero]
    | smul c u _ hu => intro x; rw [lie_smul, hu x, smul_zero]
  obtain ⟨s, hs⟩ := Module.projective_lifting_property D.mkQ LinearMap.id D.mkQ_surjective
  have hs' : ∀ q, D.mkQ (s q) = q := fun q => by
    have := LinearMap.congr_fun hs q
    simpa using this
  have hmem : ∀ x : L, x - s (D.mkQ x) ∈ D := by
    intro x
    have : D.mkQ (x - s (D.mkQ x)) = 0 := by rw [map_sub, hs', sub_self]
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
  have hmk0 : ∀ d ∈ D, D.mkQ d = 0 := fun d hd => by
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let g : L →ₗ[k] D := LinearMap.codRestrict D (LinearMap.id - s.comp D.mkQ) hmem
  let f : L →ₗ[k] ((L ⧸ D) × D) := LinearMap.prod D.mkQ g
  let f' : ((L ⧸ D) × D) →ₗ[k] L := LinearMap.coprod s D.subtype
  have e1 : f.comp f' = LinearMap.id := by
    refine LinearMap.ext fun ⟨q, d⟩ => ?_
    have hq : D.mkQ (s q + (d : L)) = q := by rw [map_add, hs', hmk0 _ d.2, add_zero]
    refine Prod.ext ?_ (Subtype.ext ?_)
    · exact hq
    · show (s q + (d : L)) - s (D.mkQ (s q + (d : L))) = (d : L)
      rw [hq, add_sub_cancel_left]
  have e2 : f'.comp f = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    show s (D.mkQ x) + (x - s (D.mkQ x)) = x
    abel
  refine ⟨s, LinearEquiv.ofLinear f f' e1 e2, hs', fun x => rfl, fun x y => ⟨hmk0 _ (hbr x y), ?_⟩⟩
  show ⁅x, y⁆ - s (D.mkQ ⁅x, y⁆) = ⁅s (D.mkQ x), s (D.mkQ y)⁆
  rw [hmk0 _ (hbr x y), map_zero, sub_zero]
  have hx := hmem x
  have hy := hmem y
  have key : ∀ a b : L, a - s (D.mkQ a) ∈ D → b - s (D.mkQ b) ∈ D →
      ⁅a, b⁆ = ⁅s (D.mkQ a), s (D.mkQ b)⁆ := by
    intro a b ha hb
    have h1 : ⁅a, b⁆ = ⁅a, s (D.mkQ b)⁆ := by
      have := hcentral _ hb a
      rwa [lie_sub, sub_eq_zero] at this
    have h3 : ⁅s (D.mkQ b), a⁆ = ⁅s (D.mkQ b), s (D.mkQ a)⁆ := by
      have := hcentral _ ha (s (D.mkQ b))
      rwa [lie_sub, sub_eq_zero] at this
    rw [h1, ← lie_skew, h3, lie_skew]
  exact key x y hx hy
end OMAAux_S_mo_385925

theorem OMA.solution : type_of% @OMA.S_mo_385925.main := by exact @OMAAux_S_mo_385925.main_aux
