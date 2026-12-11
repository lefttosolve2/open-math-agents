import OMAStatements.S_mo_51680

namespace OMA.R_mo_51680_R1

open OMA.S_mo_51680

private theorem preimage_mul_image {G : Type} [Group G] {K : Subgroup G}
    (g : K) (A : Set G) :
    Subtype.val ⁻¹' ((fun x : G => (g : G) * x) '' A) =
      (fun x : K => g * x) '' (Subtype.val ⁻¹' A) := by
  ext x
  constructor
  · rintro ⟨a, ha, hax⟩
    refine ⟨g⁻¹ * x, ?_, by simp⟩
    change (g : G)⁻¹ * (x : G) ∈ A
    rw [← hax]
    simpa using ha
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(a : G), ha, rfl⟩

private theorem amenable_of_fg_subgroups {G : Type} [Group G]
    (hfg : ∀ s : Finset G, Amenable (Subgroup.closure (s : Set G))) : Amenable G := by
  classical
  let Means := Set G → Set.Icc (0 : ℝ) 1
  let family (s : Finset G) : Set Means := {m |
    (m Set.univ : ℝ) = 1 ∧
    (∀ A B : Set G, Disjoint A B → (m (A ∪ B) : ℝ) = (m A : ℝ) + (m B : ℝ)) ∧
    ∀ g ∈ s, ∀ A : Set G, (m ((fun x : G => g * x) '' A) : ℝ) = (m A : ℝ)}
  have heval (A : Set G) : Continuous (fun m : Means => (m A : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply A)
  have hclosed (s : Finset G) : IsClosed (family s) := by
    have hnorm := isClosed_eq (heval Set.univ) (continuous_const (y := (1 : ℝ)))
    have hadd : IsClosed {m : Means | ∀ A B : Set G, Disjoint A B →
        (m (A ∪ B) : ℝ) = (m A : ℝ) + (m B : ℝ)} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun A => isClosed_iInter fun B => isClosed_iInter fun _ =>
        isClosed_eq (heval (A ∪ B)) ((heval A).add (heval B))
    have hinv : IsClosed {m : Means | ∀ g ∈ s, ∀ A : Set G,
        (m ((fun x : G => g * x) '' A) : ℝ) = (m A : ℝ)} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_iInter fun A =>
        isClosed_eq (heval ((fun x : G => g * x) '' A)) (heval A)
    exact hnorm.inter (hadd.inter hinv)
  have hnonempty (s : Finset G) : (family s).Nonempty := by
    let K := Subgroup.closure (s : Set G)
    obtain ⟨μ, hpos, hnorm, hadd, hinv⟩ := hfg s
    have hle (A : Set K) : μ A ≤ 1 := by
      have h := hadd A Aᶜ disjoint_compl_right
      rw [Set.union_compl_self, hnorm] at h
      linarith only [h, hpos Aᶜ]
    let m : Means := fun A =>
      ⟨μ (Subtype.val ⁻¹' A), hpos _, hle _⟩
    refine ⟨m, hnorm, ?_, ?_⟩
    · intro A B hAB
      exact hadd _ _ (hAB.preimage Subtype.val)
    · intro g hg A
      let g' : K := ⟨g, Subgroup.subset_closure hg⟩
      change μ (Subtype.val ⁻¹' ((fun x : G => (g' : G) * x) '' A)) = _
      rw [preimage_mul_image]
      exact hinv g' _
  have hdir : Directed (· ⊇ ·) family := by
    intro s t
    refine ⟨s ∪ t, ?_, ?_⟩
    · rintro m ⟨hnorm, hadd, hinv⟩
      exact ⟨hnorm, hadd, fun g hg => hinv g (Finset.mem_union_left t hg)⟩
    · rintro m ⟨hnorm, hadd, hinv⟩
      exact ⟨hnorm, hadd, fun g hg => hinv g (Finset.mem_union_right s hg)⟩
  obtain ⟨m, hm⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    family hdir hnonempty (fun s => (hclosed s).isCompact) hclosed
  have hs (s : Finset G) : m ∈ family s := Set.mem_iInter.mp hm s
  exact ⟨fun A => m A, fun A => (m A).2.1, (hs ∅).1, (hs ∅).2.1,
    fun g A => (hs {g}).2.2 g (Finset.mem_singleton_self g) A⟩

/-- The same perturbation constant works for the regular representations of finitely generated subgroups. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Countable G]
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis G ℂ H) (lam : G → H →L[ℂ] H) (C : ℝ),
    0 < C → (∀ g x, lam g (b x) = b (g * x)) →
    (∀ T : H →L[ℂ] H,
      Metric.infDist T {S : H →L[ℂ] H | ∀ g, S * lam g = lam g * S} ≤
        C * ⨆ g, ‖lam g * T - T * lam g‖) →
    ∀ s : Finset G, let K := Subgroup.closure (s : Set G)
      ∃ (L : Type) (_ : NormedAddCommGroup L) (_ : InnerProductSpace ℂ L) (_ : CompleteSpace L)
        (d : HilbertBasis K ℂ L) (ρ : K → L →L[ℂ] L),
        (∀ k x, ρ k (d x) = d (k * x)) ∧
        ∀ T : L →L[ℂ] L,
          Metric.infDist T {S : L →L[ℂ] L | ∀ k, S * ρ k = ρ k * S} ≤
            C * ⨆ k, ‖ρ k * T - T * ρ k‖

/-- The perturbation inequality forces amenability for finitely generated groups. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Countable G] [Group.FG G]
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis G ℂ H) (lam : G → H →L[ℂ] H),
    (∀ g x, lam g (b x) = b (g * x)) →
    (∃ C : ℝ, 0 < C ∧ ∀ T : H →L[ℂ] H,
      Metric.infDist T {S : H →L[ℂ] H | ∀ g, S * lam g = lam g * S} ≤
        C * ⨆ g, ‖lam g * T - T * lam g‖) →
    Amenable G

theorem main : H1 → H2 → type_of% @OMA.S_mo_51680.main := by
  rintro h₁ h₂ G _ _ H _ _ _ b lam hlam ⟨C, hC, hbound⟩
  apply amenable_of_fg_subgroups
  intro s
  obtain ⟨L, hnorm, hipp, hcomplete, d, ρ, hρ, hsubgroup⟩ := h₁ G H b lam C hC hlam hbound s
  let _ := hnorm
  let _ := hipp
  let _ := hcomplete
  exact h₂ (Subgroup.closure (s : Set G)) L d ρ hρ ⟨C, hC, hsubgroup⟩

end OMA.R_mo_51680_R1
