-- Upstream: statements/mo-473464.lean (declaration OMA.S_mo_473464.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_473464
import Mathlib

namespace OMA.S_mo_473464

theorem normal_sInter (ℒ : Set (Set Formula)) (h : ∀ L ∈ ℒ, IsNormalModalLogic L) :
    IsNormalModalLogic (⋂₀ ℒ) := by
  refine ⟨fun φ ψ L hL => (h L hL).1 φ ψ, fun φ ψ χ L hL => (h L hL).2.1 φ ψ χ,
    fun φ L hL => (h L hL).2.2.1 φ, fun φ ψ L hL => (h L hL).2.2.2.1 φ ψ,
    fun φ ψ h1 h2 L hL => (h L hL).2.2.2.2.1 φ ψ (h1 L hL) (h2 L hL),
    fun φ h1 L hL => (h L hL).2.2.2.2.2.1 φ (h1 L hL),
    fun φ σ h1 L hL => (h L hL).2.2.2.2.2.2 φ σ (h1 L hL)⟩

theorem normal_logicSum (ℒ : Set (Set Formula)) : IsNormalModalLogic (logicSum ℒ) := by
  refine ⟨fun φ ψ K hK _ => hK.1 φ ψ, fun φ ψ χ K hK _ => hK.2.1 φ ψ χ,
    fun φ K hK _ => hK.2.2.1 φ, fun φ ψ K hK _ => hK.2.2.2.1 φ ψ,
    fun φ ψ h1 h2 K hK hs => hK.2.2.2.2.1 φ ψ (h1 K hK hs) (h2 K hK hs),
    fun φ h1 K hK hs => hK.2.2.2.2.2.1 φ (h1 K hK hs),
    fun φ σ h1 K hK hs => hK.2.2.2.2.2.2 φ σ (h1 K hK hs)⟩

theorem sub_logicSum (ℒ : Set (Set Formula)) : ∀ L ∈ ℒ, L ⊆ logicSum ℒ :=
  fun L hL _ hφ _ _ hs => hs L hL hφ

theorem logicSum_le (ℒ : Set (Set Formula)) (K : Set Formula) (hK : IsNormalModalLogic K)
    (hs : ∀ L ∈ ℒ, L ⊆ K) : logicSum ℒ ⊆ K := fun _ hφ => hφ K hK hs

theorem forces_subst (F : KripkeFrame) (V : ℕ → F.W → Prop) (σ : ℕ → Formula) :
    ∀ (φ : Formula) (w : F.W),
      Forces F V w (φ.subst σ) ↔ Forces F (fun n u => Forces F V u (σ n)) w φ
  | .atom n, w => by simp only [Formula.subst, Forces]
  | .bot, w => by simp only [Formula.subst, Forces]
  | .imp φ ψ, w => by
      simp only [Formula.subst, Forces]
      rw [forces_subst F V σ φ w, forces_subst F V σ ψ w]
  | .box φ, w => by
      simp only [Formula.subst, Forces]
      exact forall_congr' fun u => imp_congr_right fun _ => forces_subst F V σ φ u

theorem normal_frameLogic (F : KripkeFrame) : IsNormalModalLogic (FrameLogic F) := by
  refine ⟨fun φ ψ V w => ?_, fun φ ψ χ V w => ?_, fun φ V w => ?_, fun φ ψ V w => ?_,
    fun φ ψ h1 h2 V w => ?_, fun φ h1 V w => ?_, fun φ σ h1 V w => ?_⟩
  · simp only [Forces]; exact fun a _ => a
  · simp only [Forces]; exact fun a b c => a c (b c)
  · simp only [Forces]; exact fun a => Classical.byContradiction a
  · simp only [Forces]; exact fun a b u hu => a u hu (b u hu)
  · exact h2 V w (h1 V w)
  · simp only [Forces]; exact fun u _ => h1 V u
  · exact (forces_subst F V σ φ w).2 (h1 _ w)

theorem forces_listImp (F : KripkeFrame) (V : ℕ → F.W → Prop) (w : F.W) :
    ∀ (Δ : List Formula) (ψ : Formula), Forces F V w (listImp Δ ψ) →
      (∀ χ ∈ Δ, Forces F V w χ) → Forces F V w ψ
  | [], ψ, h, _ => h
  | φ :: Δ, ψ, h, hΔ => by
      simp only [listImp, Forces] at h
      exact forces_listImp F V w Δ ψ (h (hΔ φ (by simp))) (fun χ hχ => hΔ χ (by simp [hχ]))

theorem sound (L Γ : Set Formula) (F : KripkeFrame) (V : ℕ → F.W → Prop) (w : F.W)
    (hF : IsFrameOf L F) (hΓ : ∀ φ ∈ Γ, Forces F V w φ) : Consistent L Γ := by
  rintro ⟨Δ, hΔ, hL⟩
  have := forces_listImp F V w Δ .bot (hF _ hL V w) (fun χ hχ => hΓ χ (hΔ χ hχ))
  simpa only [Forces] using this

section Hilbert
variable {L : Set Formula} (hL : IsNormalModalLogic L)
include hL

theorem mp' {A B : Formula} (h1 : A ∈ L) (h2 : Formula.imp A B ∈ L) : B ∈ L :=
  hL.2.2.2.2.1 A B h1 h2

theorem k1 {A : Formula} (B : Formula) (h : A ∈ L) : Formula.imp B A ∈ L :=
  mp' hL h (hL.1 A B)

theorem liftImp {X Y : Formula} (φ : Formula) (h : Formula.imp X Y ∈ L) :
    Formula.imp (Formula.imp φ X) (Formula.imp φ Y) ∈ L :=
  mp' hL (k1 hL φ h) (hL.2.1 φ X Y)

theorem syl {A B C : Formula} (h1 : Formula.imp A B ∈ L) (h2 : Formula.imp B C ∈ L) :
    Formula.imp A C ∈ L :=
  mp' hL h1 (liftImp hL A h2)

theorem idImp (A : Formula) : Formula.imp A A ∈ L :=
  mp' hL (hL.1 A A) (mp' hL (hL.1 A (Formula.imp A A)) (hL.2.1 A (Formula.imp A A) A))

theorem listImp_mono {X Y : Formula} (h : Formula.imp X Y ∈ L) :
    ∀ Δ : List Formula, Formula.imp (listImp Δ X) (listImp Δ Y) ∈ L
  | [] => h
  | φ :: Δ => liftImp hL φ (listImp_mono h Δ)

theorem listImp_prepend {A : Formula} (h : A ∈ L) : ∀ Δ : List Formula, listImp Δ A ∈ L
  | [] => h
  | φ :: Δ => k1 hL φ (listImp_prepend h Δ)

theorem imp_listImp (ψ : Formula) : ∀ Δ : List Formula, Formula.imp ψ (listImp Δ ψ) ∈ L
  | [] => idImp hL ψ
  | a :: Δ => syl hL (imp_listImp ψ Δ) (hL.1 _ a)

end Hilbert

theorem listImp_append (ψ : Formula) :
    ∀ Δ Δ' : List Formula, listImp (Δ ++ Δ') ψ = listImp Δ (listImp Δ' ψ)
  | [], _ => rfl
  | φ :: Δ, Δ' => by simp only [List.cons_append, listImp, listImp_append ψ Δ Δ']

theorem complete_univ : StronglyKripkeComplete Set.univ := by
  refine ⟨⟨fun _ _ => trivial, fun _ _ _ => trivial, fun _ => trivial, fun _ _ => trivial,
    fun _ _ _ _ => trivial, fun _ _ => trivial, fun _ _ _ => trivial⟩, fun Γ hΓ => ?_⟩
  exact absurd ⟨[], fun _ h => absurd h (List.not_mem_nil), trivial⟩ hΓ

theorem complete_inter (L₁ L₂ : Set Formula) (h₁ : StronglyKripkeComplete L₁)
    (h₂ : StronglyKripkeComplete L₂) : StronglyKripkeComplete (L₁ ∩ L₂) := by
  have n1 := h₁.1
  have n2 := h₂.1
  refine ⟨?_, fun Γ hΓ => ?_⟩
  · refine ⟨fun φ ψ => ⟨n1.1 φ ψ, n2.1 φ ψ⟩, fun φ ψ χ => ⟨n1.2.1 φ ψ χ, n2.2.1 φ ψ χ⟩,
      fun φ => ⟨n1.2.2.1 φ, n2.2.2.1 φ⟩, fun φ ψ => ⟨n1.2.2.2.1 φ ψ, n2.2.2.2.1 φ ψ⟩,
      fun φ ψ a b => ⟨n1.2.2.2.2.1 φ ψ a.1 b.1, n2.2.2.2.2.1 φ ψ a.2 b.2⟩,
      fun φ a => ⟨n1.2.2.2.2.2.1 φ a.1, n2.2.2.2.2.2.1 φ a.2⟩,
      fun φ σ a => ⟨n1.2.2.2.2.2.2 φ σ a.1, n2.2.2.2.2.2.2 φ σ a.2⟩⟩
  · by_cases c1 : Consistent L₁ Γ
    · obtain ⟨F, V, w, hF, hw⟩ := h₁.2 Γ c1
      exact ⟨F, V, w, fun φ hφ => hF φ hφ.1, hw⟩
    · by_cases c2 : Consistent L₂ Γ
      · obtain ⟨F, V, w, hF, hw⟩ := h₂.2 Γ c2
        exact ⟨F, V, w, fun φ hφ => hF φ hφ.2, hw⟩
      · exfalso
        apply hΓ
        unfold Consistent at c1 c2
        rw [not_not] at c1 c2
        obtain ⟨Δ₁, hΔ₁, e₁⟩ := c1
        obtain ⟨Δ₂, hΔ₂, e₂⟩ := c2
        refine ⟨Δ₁ ++ Δ₂, fun ψ hψ => ?_, ?_, ?_⟩
        · rcases List.mem_append.1 hψ with h | h
          · exact hΔ₁ ψ h
          · exact hΔ₂ ψ h
        · rw [listImp_append]
          exact mp' n1 e₁ (listImp_mono n1 (imp_listImp n1 _ Δ₂) Δ₁)
        · rw [listImp_append]
          exact listImp_prepend n2 e₂ Δ₁

end OMA.S_mo_473464

open OMA.S_mo_473464 in
theorem OMA.solution : type_of% @OMA.S_mo_473464.main := by
  refine ⟨fun ℒ => ⟨normal_sInter ℒ, normal_logicSum ℒ, sub_logicSum ℒ, logicSum_le ℒ⟩,
    fun F => ⟨normal_frameLogic F, fun ℒ => ⟨fun h L hL φ hφ => h φ (sub_logicSum ℒ L hL hφ),
      fun h φ hφ => logicSum_le ℒ (FrameLogic F) (normal_frameLogic F) (fun L hL _ hψ => h L hL _ hψ) hφ⟩⟩,
    fun L Γ F V w _ hF hΓ => sound L Γ F V w hF hΓ, ⟨complete_univ, complete_inter⟩, ?_⟩
  intro C hC hsum S hS
  refine ⟨⟨logicSum S, hsum S hS, sub_logicSum S, fun K hK hb => logicSum_le S K (hC K hK) hb⟩, ?_⟩
  let T : Set (Set Formula) := {K | K ∈ C ∧ ∀ L ∈ S, K ⊆ L}
  refine ⟨logicSum T, hsum T (fun K hK => hK.1), fun L hL => ?_, fun K hK hb => ?_⟩
  · exact logicSum_le T L (hC L (hS hL)) (fun K hK => hK.2 L hL)
  · exact sub_logicSum T K ⟨hK, hb⟩
