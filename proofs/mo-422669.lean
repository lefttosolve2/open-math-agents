import OMAStatements.S_mo_422669

noncomputable section

open scoped Manifold ContDiff

namespace OMA.S_mo_422669

/-- The trivial subgroup is closed in a `T1` group. -/
def trivialClosed (G : Type*) [Group G] [TopologicalSpace G] [T1Space G] :
    ClosedSubgroup G where
  toSubgroup := ⊥
  isClosed' := by
    change IsClosed ((⊥ : Subgroup G) : Set G)
    rw [Subgroup.coe_bot]
    exact isClosed_singleton

/-- The circle graph `{(z, z ^ n) | z ∈ S¹}` inside `S¹ × S¹`. -/
def graph (n : ℕ) : ClosedSubgroup (Circle × Circle) where
  carrier := {p | p.1 ^ n = p.2}
  mul_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Prod.fst_mul, Prod.snd_mul, mul_pow, ha, hb]
  one_mem' := by
    rw [Set.mem_ofPred_eq]
    simp
  inv_mem' {a} ha := by
    rw [Set.mem_ofPred_eq] at ha ⊢
    rw [Prod.fst_inv, Prod.snd_inv, inv_pow, ha]
  isClosed' := isClosed_eq ((continuous_pow n).comp continuous_fst) continuous_snd

@[simp] lemma mem_graph {n : ℕ} {p : Circle × Circle} :
    p ∈ (graph n).toSubgroup ↔ p.1 ^ n = p.2 := by
  rfl

/-- Projection to the first coordinate is a topological-group isomorphism onto the graph. -/
def graphMulEquiv (n : ℕ) : ↥(graph n).toSubgroup ≃ₜ* Circle where
  toFun x := x.1.1
  invFun z := ⟨(z, z ^ n), by simp [mem_graph]⟩
  left_inv x := Subtype.ext (Prod.ext rfl (mem_graph.mp x.property))
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun :=
    Continuous.subtype_mk (continuous_id.prodMk ((continuous_pow n).comp continuous_id))
      (fun z => by simp [mem_graph])

/-- `S¹ ≃ S¹` as the unique map `Fin 1 → S¹`. -/
def circleFin1 : Circle ≃ₜ* (Fin 1 → Circle) where
  toFun z _ := z
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := by
    funext i
    exact congrArg f (Subsingleton.elim (0 : Fin 1) i)
  map_mul' _ _ := rfl
  continuous_toFun := continuous_pi (fun _ => continuous_id)
  continuous_invFun := continuous_apply 0

/-- Equal normal subgroups have homeomorphic quotient groups. -/
def quotientOfEqCont {G : Type*} [Group G] [TopologicalSpace G]
    {M N : Subgroup G} [M.Normal] [N.Normal] (h : M = N) :
    (G ⧸ M) ≃ₜ* (G ⧸ N) where
  toMulEquiv := QuotientGroup.quotientMulEquivOfEq h
  continuous_toFun := by
    rw [(QuotientGroup.isQuotientMap_mk M).continuous_iff]
    have heq : (QuotientGroup.quotientMulEquivOfEq h).toFun ∘ (QuotientGroup.mk : G → G ⧸ M) =
        (QuotientGroup.mk : G → G ⧸ N) := by
      funext x
      exact QuotientGroup.quotientMulEquivOfEq_mk h x
    rw [heq]
    exact QuotientGroup.continuous_mk
  continuous_invFun := by
    rw [(QuotientGroup.isQuotientMap_mk N).continuous_iff]
    have heq : (QuotientGroup.quotientMulEquivOfEq h).invFun ∘ (QuotientGroup.mk : G → G ⧸ N) =
        (QuotientGroup.mk : G → G ⧸ M) := by
      funext x
      rfl
    rw [heq]
    exact QuotientGroup.continuous_mk

/-- The quotient by the trivial subgroup is the group itself, topologically. -/
def quotientBotCont (G : Type*) [Group G] [TopologicalSpace G] :
    (G ⧸ (⊥ : Subgroup G)) ≃ₜ* G where
  toMulEquiv := QuotientGroup.quotientBot
  continuous_toFun := by
    rw [(QuotientGroup.isQuotientMap_mk (⊥ : Subgroup G)).continuous_iff]
    have heq : QuotientGroup.quotientBot.toFun ∘ (QuotientGroup.mk : G → G ⧸ (⊥ : Subgroup G)) =
        id := by
      funext g
      dsimp [QuotientGroup.quotientBot, QuotientGroup.quotientKerEquivOfRightInverse]
      exact QuotientGroup.kerLift_mk (MonoidHom.id G) g
    rw [heq]
    exact continuous_id
  continuous_invFun := QuotientGroup.continuous_mk.comp continuous_id

/-- `z ^ k ≠ 1` for `z = exp(2π / (k + 1))` and `k > 0`. -/
lemma circle_exp_pow_ne_one (k : ℕ) (hk : 0 < k) :
    Circle.exp (2 * Real.pi / (k + 1 : ℝ)) ^ k ≠ 1 := by
  intro h
  rw [← Circle.exp_natCast_mul, Circle.exp_eq_one] at h
  obtain ⟨t, ht⟩ := h
  have hden : (k + 1 : ℝ) ≠ 0 := by positivity
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hmul : (k : ℝ) * (2 * Real.pi) = (t : ℝ) * (2 * Real.pi) * (k + 1 : ℝ) := by
    calc
      (k : ℝ) * (2 * Real.pi)
          = (k : ℝ) * (2 * Real.pi / (k + 1 : ℝ) * (k + 1 : ℝ)) := by
            rw [div_mul_cancel₀ _ hden]
      _ = (k : ℝ) * (2 * Real.pi / (k + 1 : ℝ)) * (k + 1 : ℝ) := by
            rw [← mul_assoc]
      _ = (t : ℝ) * (2 * Real.pi) * (k + 1 : ℝ) := by rw [ht]
  have hkcast : (k : ℝ) = (t : ℝ) * (k + 1 : ℝ) :=
    mul_right_cancel₀ hpi <| by
      calc
        (k : ℝ) * ((2 : ℝ) * Real.pi) = (t : ℝ) * (2 * Real.pi) * (k + 1 : ℝ) := hmul
        _ = ((t : ℝ) * (k + 1 : ℝ)) * ((2 : ℝ) * Real.pi) := by ring
  have hkp : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hposk : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hltk : (k : ℝ) < (k + 1 : ℝ) := by exact_mod_cast Nat.lt_succ_self k
  rw [hkcast] at hposk
  have ht0 : (0 : ℝ) < t := (mul_pos_iff_of_pos_right hkp).mp hposk
  have hlt : (t : ℝ) * (k + 1 : ℝ) < (k + 1 : ℝ) := by
    rw [← hkcast]
    exact hltk
  have ht1 : (t : ℝ) < 1 :=
    (mul_lt_mul_iff_of_pos_right hkp).mp <| by
      rw [one_mul]
      exact hlt
  have ht0' : 0 < t := by exact_mod_cast ht0
  have ht1' : t < 1 := by exact_mod_cast ht1
  omega

lemma graph_ne_of_lt {n m : ℕ} (hnm : n < m) : graph n ≠ graph m := by
  let k : ℕ := m - n
  have hk : 0 < k := Nat.sub_pos_of_lt hnm
  have hsum : n + k = m := Nat.add_sub_of_le hnm.le
  let z : Circle := Circle.exp (2 * Real.pi / (k + 1 : ℝ))
  have hz : z ^ k ≠ 1 := circle_exp_pow_ne_one k hk
  intro heq
  have hmem : z ^ n = z ^ m := by
    have hm : (z, z ^ m) ∈ (graph m).toSubgroup := by
      rw [mem_graph]
    have hn : (z, z ^ m) ∈ (graph n).toSubgroup := heq.symm ▸ hm
    rw [mem_graph] at hn
    exact hn
  have hcancel : z ^ n * z ^ k = z ^ n * 1 := by
    rw [← pow_add, hsum, ← hmem, mul_one]
  exact hz (mul_left_cancel hcancel)

lemma graph_injective : Function.Injective graph := by
  intro n m h
  rcases lt_trichotomy n m with hlt | heq | hgt
  · exact absurd h (graph_ne_of_lt hlt)
  · exact heq
  · exact absurd h.symm (graph_ne_of_lt hgt)

lemma trivial_le_graph (n : ℕ) : trivialClosed (Circle × Circle) ≤ graph n := by
  intro x hx
  rw [Subgroup.mem_bot.mp hx]
  exact one_mem (graph n)

/-- `K_n / {1}` is a circle. -/
lemma graph_quotient_isTorus (n : ℕ) :
    IsTorus (↥(graph n).toSubgroup ⧸
      (⊥ : Subgroup (Circle × Circle)).subgroupOf (graph n).toSubgroup) := by
  let e₁ := quotientOfEqCont (Subgroup.bot_subgroupOf (graph n).toSubgroup)
  let e₂ := quotientBotCont (↥(graph n).toSubgroup)
  exact ⟨1, ⟨e₁.trans (e₂.trans ((graphMulEquiv n).trans circleFin1))⟩⟩

lemma isCotoral_trivial_graph (n : ℕ) :
    IsCotoral (trivialClosed (Circle × Circle)) (graph n) :=
  ⟨trivial_le_graph n, inferInstance, graph_quotient_isTorus n⟩

/-- Conjugation is the identity on subgroups of an abelian group. -/
lemma conj_map_eq {G : Type*} [CommGroup G] (K : Subgroup G) (g : G) :
    K.map (MulAut.conj g).toMonoidHom = K := by
  ext x
  simp only [Subgroup.mem_map, MulAut.conj_apply, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have : g * y * g⁻¹ = y := by
      rw [mul_comm g y, mul_assoc, mul_inv_cancel, mul_one]
    rw [this]
    exact hy
  · intro hx
    refine ⟨x, hx, ?_⟩
    rw [mul_comm g x, mul_assoc, mul_inv_cancel, mul_one]

end OMA.S_mo_422669

open OMA.S_mo_422669
open scoped Manifold ContDiff

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422669.main) := by
  intro claim
  have claimG := claim (Circle × Circle)
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
    ((𝓡 1).prod (𝓡 1))
    (trivialClosed (Circle × Circle))
  obtain ⟨s, hs⟩ := claimG
  obtain ⟨K, hK, hKs⟩ :=
    (Set.infinite_range_of_injective graph_injective).exists_notMem_finite
      (Finset.finite_toSet s)
  obtain ⟨n, rfl⟩ := hK
  obtain ⟨L, hLs, hconj⟩ := hs (graph n) (isCotoral_trivial_graph n)
  obtain ⟨g, hg⟩ := hconj
  have hsub : (graph n).toSubgroup = L.toSubgroup := by
    rw [← hg]
    exact (conj_map_eq (graph n).toSubgroup g).symm
  exact hKs (ClosedSubgroup.toSubgroup_injective hsub ▸ hLs)

end
