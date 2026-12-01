import OMAStatements.S_mo_127257
import Mathlib

/-!
Proof of mo-127257, for any real vector space `V` (here `V = ℝ ⊗[ℚ] H`). A complex structure `J`
gives the pair of graphs `{(x, -J x)}` and `{(x, J x)}` (the `-i` and `+i` eigenspaces of the
complexification `V × V`). Conversely, in a Hodge pair `(d₁, d₂)` the space `d₁` is the graph of a
function: if `(0, z) ∈ d₁` then `(-z, 0) ∈ d₁` (multiplication by `i`) and `(-z, 0) ∈ d₂`
(conjugation), so `z = 0`; and `(x, 0) = u + v` with `u ∈ d₁`, `v ∈ d₂` gives
`(x, u₂ - v₂) = u + conj v ∈ d₁`. That function is `-J`, linear by uniqueness, and `J² = -1`
follows from invariance of `d₁` under multiplication by `i`.
-/

open OMA.S_mo_127257

namespace OMA.P_mo_127257

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem uniq (d : Hodge V) {x y y' : V} (h : (x, y) ∈ d.val.1) (h' : (x, y') ∈ d.val.1) :
    y = y' := by
  have h0 : ((0 : V), y - y') ∈ d.val.1 := by
    have := sub_mem h h'
    simpa using this
  have h1 : (-(y - y'), (0 : V)) ∈ d.val.1 := d.prop.2.1 _ _ h0
  have h2 : (-(y - y'), (0 : V)) ∈ d.val.2 := by
    have := (d.prop.2.2.2 (-(y - y')) 0).1 h1
    simpa using this
  have h3 : (-(y - y'), (0 : V)) ∈ d.val.1 ⊓ d.val.2 := ⟨h1, h2⟩
  rw [d.prop.1.inf_eq_bot, Submodule.mem_bot, Prod.ext_iff] at h3
  have := h3.1
  simp only [Prod.fst_zero, neg_eq_zero, sub_eq_zero] at this
  exact this

theorem exist (d : Hodge V) (x : V) : ∃ y, (x, y) ∈ d.val.1 := by
  have hx : (x, (0 : V)) ∈ d.val.1 ⊔ d.val.2 := by
    rw [d.prop.1.sup_eq_top]; trivial
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 hx
  have hv' : (v.1, -v.2) ∈ d.val.1 := (d.prop.2.2.2 v.1 (-v.2)).2 (by simpa using hv)
  refine ⟨u.2 - v.2, ?_⟩
  have := add_mem hu hv'
  have e1 : u.1 + v.1 = x := by rw [← Prod.fst_add, huv]
  convert this using 1
  ext
  · simp [e1]
  · simp [sub_eq_add_neg]

noncomputable def g (d : Hodge V) (x : V) : V := Classical.choose (exist d x)

theorem g_spec (d : Hodge V) (x : V) : (x, g d x) ∈ d.val.1 := Classical.choose_spec (exist d x)

theorem g_eq (d : Hodge V) {x y : V} (h : (x, y) ∈ d.val.1) : g d x = y := uniq d (g_spec d x) h

noncomputable def toJ (d : Hodge V) : ComplexStructure V :=
  ⟨{ toFun := fun x => -g d x
     map_add' := fun x x' => by
       have h := add_mem (g_spec d x) (g_spec d x')
       rw [Prod.mk_add_mk] at h
       rw [g_eq d h, neg_add]
     map_smul' := fun c x => by
       have h := Submodule.smul_mem _ c (g_spec d x)
       rw [Prod.smul_mk] at h
       rw [g_eq d h]
       simp },
   fun x => by
     simp only [LinearMap.coe_mk, AddHom.coe_mk, neg_neg]
     have := d.prop.2.1 _ _ (g_spec d x)
     rw [g_eq d this]⟩

def toHodge (J : ComplexStructure V) : Hodge V :=
  ⟨((-J.val).graph, J.val.graph), by
    have hJ := J.prop
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [Submodule.disjoint_def]
      rintro ⟨x, y⟩ h1 h2
      simp only [LinearMap.mem_graph_iff, LinearMap.neg_apply] at h1 h2
      have e : J.val x = 0 := by
        have h3 : J.val x + J.val x = 0 := by
          nth_rw 1 [h2.symm.trans h1]
          exact neg_add_cancel _
        have h4 : (2 : ℝ) • J.val x = 0 := by rw [two_smul]; exact h3
        exact (smul_eq_zero.1 h4).resolve_left two_ne_zero
      have ex : x = 0 := by
        have := hJ x
        rw [e, map_zero] at this
        exact (neg_eq_zero.1 this.symm)
      ext
      · simpa using ex
      · simp [h2, e]
    · rw [codisjoint_iff, eq_top_iff]
      rintro ⟨a, b⟩ -
      refine Submodule.mem_sup.2 ⟨((1/2 : ℝ) • (a + J.val b), -J.val ((1/2 : ℝ) • (a + J.val b))),
        ?_, ((1/2 : ℝ) • (a - J.val b), J.val ((1/2 : ℝ) • (a - J.val b))), ?_, ?_⟩
      · simp [LinearMap.mem_graph_iff]
      · simp [LinearMap.mem_graph_iff]
      · simp only [map_smul, map_add, map_sub, hJ, Prod.mk_add_mk]
        ext
        · simp only
          module
        · simp only
          module
    · intro x y h
      simp only [LinearMap.mem_graph_iff, LinearMap.neg_apply] at h ⊢
      rw [h]
      simp only [map_neg, hJ, neg_neg]
    · intro x y h
      simp only [LinearMap.mem_graph_iff] at h ⊢
      rw [h]
      simp only [map_neg, hJ, neg_neg]
    · intro x y
      simp only [LinearMap.mem_graph_iff, LinearMap.neg_apply]
      constructor
      · intro h; rw [h, neg_neg]
      · intro h; rw [← h, neg_neg]⟩

noncomputable def equiv : ComplexStructure V ≃ Hodge V where
  toFun := toHodge
  invFun := toJ
  left_inv J := by
    apply Subtype.ext
    ext x
    have h : (x, (-J.val) x) ∈ (toHodge J).val.1 := by
      simp [toHodge, LinearMap.mem_graph_iff]
    simp only [toJ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [g_eq _ h]
    simp
  right_inv d := by
    have h1 : ∀ x y : V, (x, y) ∈ d.val.1 ↔ y = g d x := fun x y =>
      ⟨fun h => (g_eq d h).symm, fun h => h ▸ g_spec d x⟩
    apply Subtype.ext
    apply Prod.ext
    · ext ⟨x, y⟩
      simp only [toHodge, toJ, LinearMap.mem_graph_iff, LinearMap.neg_apply, LinearMap.coe_mk,
        AddHom.coe_mk, neg_neg]
      exact (h1 x y).symm
    · ext ⟨x, y⟩
      simp only [toHodge, toJ, LinearMap.mem_graph_iff, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← neg_neg y, ← (d.prop.2.2.2 x (-y)), h1, neg_neg]
      constructor
      · intro h; rw [h, neg_neg]
      · intro h; rw [← h, neg_neg]

end OMA.P_mo_127257

open OMA.P_mo_127257 in
theorem OMA.solution : type_of% @OMA.S_mo_127257.main := by
  intro H _ _ _
  refine ⟨equiv, ?_⟩
  intro J x y
  show (x, y) ∈ (toHodge J).val.1 ↔ _
  simp [toHodge, LinearMap.mem_graph_iff]
