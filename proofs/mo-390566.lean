import OMAStatements.S_mo_390566

namespace OMA.X_mo_390566

open Filter Topology

lemma topLength_congr {P Q : Type*} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
    OMA.S_mo_390566.topLength (P := P) = OMA.S_mo_390566.topLength (P := Q) := by
  unfold OMA.S_mo_390566.topLength
  refine iSup_congr fun n => ?_
  have hiff : Nonempty (Fin (n + 1) ↪o P) ↔ Nonempty (Fin (n + 1) ↪o Q) :=
    ⟨fun ⟨f⟩ => ⟨f.trans e.toOrderEmbedding⟩, fun ⟨f⟩ => ⟨f.trans e.symm.toOrderEmbedding⟩⟩
  by_cases h : Nonempty (Fin (n + 1) ↪o P)
  · have hq : Nonempty (Fin (n + 1) ↪o Q) := hiff.mp h
    simp [h, hq]
  · have hq : ¬ Nonempty (Fin (n + 1) ↪o Q) := mt hiff.mpr h
    simp [h, hq]

def pullbackSub {G V S : Type*} [Monoid G] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup S] [Module ℝ S] [TopologicalSpace S]
    (r : G →* (V →ₗ[ℝ] V)) (s : G →* (S →ₗ[ℝ] S)) (j : S →ₗ[ℝ] V)
    (hj_cont : Continuous j) (heq : ∀ g x, j (s g x) = r g (j x))
    (W : OMA.S_mo_390566.ClosedInv r) : OMA.S_mo_390566.ClosedInv s :=
  ⟨W.1.comap j, W.2.1.preimage hj_cont, fun g x hx => by
    show j (s g x) ∈ W.1
    rw [heq g x]
    exact W.2.2 g (j x) hx⟩

def pushforwardSub {G V S : Type*} [Monoid G] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup S] [Module ℝ S] [TopologicalSpace S] [TopologicalSpace G]
    (r : G →* (V →ₗ[ℝ] V)) (s : G →* (S →ₗ[ℝ] S)) (j : S →ₗ[ℝ] V)
    (hr_cont : Continuous (fun p : G × V => r p.1 p.2))
    (heq : ∀ g x, j (s g x) = r g (j x))
    (U : OMA.S_mo_390566.ClosedInv s) : OMA.S_mo_390566.ClosedInv r :=
  ⟨(U.1.map j).topologicalClosure, isClosed_closure, fun g v hv => by
    have hrg_cont : Continuous (fun x : V => r g x) :=
      hr_cont.comp (continuous_const.prodMk continuous_id)
    have hmem : r g v ∈ (fun x => r g x) '' closure (U.1.map j : Set V) := ⟨v, hv, rfl⟩
    have hsub1 : (fun x => r g x) '' closure (U.1.map j : Set V) ⊆
        closure ((fun x => r g x) '' (U.1.map j : Set V)) :=
      image_closure_subset_closure_image hrg_cont
    have hsub2 : (fun x => r g x) '' (U.1.map j : Set V) ⊆ (U.1.map j : Set V) := by
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨s g u, U.2.2 g u hu, heq g u⟩
    exact closure_mono hsub2 (hsub1 hmem)⟩

def closedInv_orderIso {G V S : Type*} [Monoid G] [TopologicalSpace G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup S] [Module ℝ S] [TopologicalSpace S]
    (r : G →* (V →ₗ[ℝ] V)) (s : G →* (S →ₗ[ℝ] S)) (j : S →ₗ[ℝ] V)
    (hj_cont : Continuous j)
    (hr_cont : Continuous (fun p : G × V => r p.1 p.2))
    (heq : ∀ g x, j (s g x) = r g (j x))
    (A : ℕ → V →ₗ[ℝ] S) (hA_cont : ∀ n, Continuous (A n))
    (hlimV : ∀ v, Tendsto (fun n => j (A n v)) atTop (𝓝 v))
    (hlimS : ∀ x, Tendsto (fun n => A n (j x)) atTop (𝓝 x))
    (hspanV : ∀ n v, j (A n v) ∈ closure (↑(Submodule.span ℝ (Set.range (fun g => r g v))) : Set V))
    (hspanS : ∀ n x, A n (j x) ∈ closure (↑(Submodule.span ℝ (Set.range (fun g => s g x))) : Set S)) :
    OMA.S_mo_390566.ClosedInv r ≃o OMA.S_mo_390566.ClosedInv s where
  toFun := pullbackSub r s j hj_cont heq
  invFun := pushforwardSub r s j hr_cont heq
  left_inv W := by
    apply Subtype.ext
    apply le_antisymm
    · change (W.1.comap j |>.map j).topologicalClosure ≤ W.1
      intro v hv
      have hsub : ((W.1.comap j).map j : Set V) ⊆ (W.1 : Set V) := by
        rintro _ ⟨x, hx, rfl⟩
        exact hx
      exact closure_minimal hsub W.2.1 hv
    · intro v hv
      change v ∈ closure (((W.1.comap j).map j : Submodule ℝ V) : Set V)
      refine mem_closure_of_tendsto (hlimV v) (Eventually.of_forall fun n => ?_)
      refine ⟨A n v, ?_, rfl⟩
      show j (A n v) ∈ W.1
      have hspan_le : (Submodule.span ℝ (Set.range (fun g => r g v)) : Set V) ⊆ (W.1 : Set V) := by
        change Submodule.span ℝ (Set.range (fun g => r g v)) ≤ W.1
        rw [Submodule.span_le]
        rintro _ ⟨g, rfl⟩
        exact W.2.2 g v hv
      exact closure_minimal hspan_le W.2.1 (hspanV n v)
  right_inv U := by
    apply Subtype.ext
    apply le_antisymm
    · intro x hx
      have hjx : j x ∈ closure (U.1.map j : Set V) := hx
      have hAn : ∀ n : ℕ, A n (j x) ∈ U.1 := by
        intro n
        have hmem : A n (j x) ∈ A n '' closure (U.1.map j : Set V) := ⟨j x, hjx, rfl⟩
        have hsub1 : A n '' closure (U.1.map j : Set V) ⊆ closure (A n '' (U.1.map j : Set V)) :=
          image_closure_subset_closure_image (hA_cont n)
        have hsub2 : A n '' (U.1.map j : Set V) ⊆ (U.1 : Set S) := by
          rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
          have hspan_le : (Submodule.span ℝ (Set.range (fun g => s g u)) : Set S) ⊆ (U.1 : Set S) := by
            change Submodule.span ℝ (Set.range (fun g => s g u)) ≤ U.1
            rw [Submodule.span_le]
            rintro _ ⟨g, rfl⟩
            exact U.2.2 g u hu
          exact closure_minimal hspan_le U.2.1 (hspanS n u)
        exact closure_minimal hsub2 U.2.1 (hsub1 hmem)
      exact U.2.1.mem_of_tendsto (hlimS x) (Eventually.of_forall hAn)
    · intro x hx
      show j x ∈ closure (U.1.map j : Set V)
      exact subset_closure ⟨x, hx, rfl⟩
  map_rel_iff' := by
    intro W₁ W₂
    constructor
    · intro hle v hv
      have h1 : v ∈ closure (((W₁.1.comap j).map j : Submodule ℝ V) : Set V) := by
        refine mem_closure_of_tendsto (hlimV v) (Eventually.of_forall fun n => ?_)
        refine ⟨A n v, ?_, rfl⟩
        show j (A n v) ∈ W₁.1
        have hspan_le : (Submodule.span ℝ (Set.range (fun g => r g v)) : Set V) ⊆ (W₁.1 : Set V) := by
          change Submodule.span ℝ (Set.range (fun g => r g v)) ≤ W₁.1
          rw [Submodule.span_le]
          rintro _ ⟨g, rfl⟩
          exact W₁.2.2 g v hv
        exact closure_minimal hspan_le W₁.2.1 (hspanV n v)
      have hsub : ((W₁.1.comap j).map j : Set V) ⊆ (W₂.1 : Set V) := by
        rintro _ ⟨x, hx, rfl⟩
        exact hle hx
      exact closure_minimal hsub W₂.2.1 h1
    · intro hle x hx
      exact hle hx

end OMA.X_mo_390566

theorem OMA.solution : type_of% @OMA.S_mo_390566.main := by
  intro G E V S _ _ _ _ _ _ _ _ _ _ _ _ _ _ r s j _ hj_cont hr_cont heq _ A hA_cont
    hlimV hlimS hspanV hspanS
  exact OMA.X_mo_390566.topLength_congr
    (OMA.X_mo_390566.closedInv_orderIso r s j hj_cont hr_cont heq A hA_cont
      hlimV hlimS hspanV hspanS)
