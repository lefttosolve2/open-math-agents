import OMAStatements.S_mo_330447

/-!
# Constructing the zero-detecting idempotent preradicals

Source: https://mathoverflow.net/questions/330447
Credit: @czm111111
Related statement proposal: @marcusbuffett (#162933).

A choice of nonzero submodules on the cyclic quotients supplies enough
generators to detect zero. Arbitrary additional generators are allowed.
No closure check on either family is required. The largest trace below
arbitrary pointwise bounds is obtained by discarding all generators
having even one image outside the bounds. A cyclic test then tells us
exactly when this trace detects zero.
-/

noncomputable section
namespace OMA.TraceClass

open OMA.S_mo_330447
universe u
variable {R : Type u} [Ring R] {M N : ModuleCat.{u} R}
  {T V : Set (ModuleCat.{u} R)} {τ : Assignment R}

lemma gen_le {S : Submodule R M}
    (h : ∀ N ∈ T, ∀ f : N →ₗ[R] M, LinearMap.range f ≤ S) : gen T M ≤ S :=
  iSup_le fun N => iSup_le fun hN => iSup_le fun f => h N hN f

lemma range_le (hN : N ∈ T) (f : N →ₗ[R] M) : LinearMap.range f ≤ gen T M :=
  le_iSup_of_le N (le_iSup_of_le hN (le_iSup_of_le f le_rfl))

lemma natural (T : Set (ModuleCat.{u} R)) (f : M →ₗ[R] N) :
    (gen T M).map f ≤ gen T N := by
  rw [Submodule.map_le_iff_le_comap]
  apply gen_le
  intro W hW g
  rw [← Submodule.map_le_iff_le_comap, ← LinearMap.range_comp]
  exact range_le hW _

lemma fixes (hN : N ∈ T) : gen T N = ⊤ := by
  have h := range_le (M := N) hN LinearMap.id
  rwa [LinearMap.range_id, top_le_iff] at h

lemma fromFixed (hτ : InX τ) (hN : τ N = ⊤) (f : N →ₗ[R] M) :
    LinearMap.range f ≤ τ M := by
  have h := hτ.1 f
  rwa [hN, Submodule.map_top] at h

lemma idempotent (T : Set (ModuleCat.{u} R)) (M : ModuleCat.{u} R) :
    gen T (ModuleCat.of R (gen T M)) = ⊤ := by
  let S := gen T M
  change gen T (ModuleCat.of R S) = ⊤
  apply Submodule.map_injective_of_injective (Submodule.injective_subtype S)
  rw [Submodule.map_subtype_top]
  refine le_antisymm (Submodule.map_subtype_le _ _) ?_
  apply gen_le
  intro N hN f
  let g : N →ₗ[R] S := f.codRestrict S fun x => range_le hN f ⟨x, rfl⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨g x, range_le (M := ModuleCat.of R S) hN g ⟨x, rfl⟩, rfl⟩

lemma compareTraces : gen T ≤ gen V ↔ ∀ N ∈ T, gen V N = ⊤ := by
  constructor
  · intro h N hN
    exact top_unique ((fixes hN).ge.trans (h N))
  · intro h M
    apply gen_le
    intro N hN f
    have hf := natural V f
    rwa [h _ hN, Submodule.map_top] at hf

/-- Every nonzero module receives an injection from one nonzero cyclic
quotient. Restriction to any of its nonzero submodules still detects it. -/
lemma detect (hT : ∀ I : Proper R, ∃ S : Submodule R (R ⧸ I.val),
    S ≠ ⊥ ∧ ModuleCat.of R S ∈ T) : InX (gen T) := by
  refine ⟨fun f => natural T f, idempotent T, ?_⟩
  intro M hm
  obtain ⟨m, hm'⟩ : ∃ m : M, m ≠ 0 := exists_ne 0
  let f := LinearMap.toSpanSingleton R M m
  have proper : LinearMap.ker f ≠ ⊤ := by
    intro h
    have h1 : (1 : R) ∈ LinearMap.ker f := h.symm ▸ Submodule.mem_top
    exact hm' ((LinearMap.toSpanSingleton_apply_one R M m).symm.trans
      (LinearMap.mem_ker.mp h1))
  obtain ⟨S, hS, hmem⟩ := hT ⟨_, proper⟩
  let g := (LinearMap.range f).subtype.comp f.quotKerEquivRange.toLinearMap
  have inject : Function.Injective g :=
    (Submodule.injective_subtype _).comp f.quotKerEquivRange.injective
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  have hgs : g s ∈ gen T M :=
    range_le (M := M) hmem (g.comp S.subtype) ⟨⟨s, hs⟩, rfl⟩
  intro hz
  rw [hz, Submodule.mem_bot] at hgs
  exact hs0 (inject (hgs.trans (map_zero g).symm))

lemma anyChoice (c : Choices R) (extra : Set (ModuleCat.{u} R)) :
    InX (gen (family c extra)) := by
  apply detect
  exact fun I => ⟨(c I).val, (c I).property, Or.inl ⟨I, rfl⟩⟩

def canonical (hτ : InX τ) : Choices R :=
  fun I => ⟨τ (ModuleCat.of R (R ⧸ I.val)),
    hτ.2.2 _ (Submodule.Quotient.nontrivial_iff.mpr I.property)⟩

lemma below (h : ∀ M, ModuleCat.of R (τ M) ∈ T) : τ ≤ gen T := by
  intro M
  have hf := natural (M := ModuleCat.of R (τ M)) (N := M) T (τ M).subtype
  rw [fixes (h M), Submodule.map_subtype_top] at hf
  exact hf

lemma presentation (hτ : InX τ) :
    τ = gen (family (canonical hτ) {M | τ M = ⊤}) := by
  apply le_antisymm
  · exact below fun M => Or.inr (hτ.2.1 M)
  · intro M
    apply gen_le
    rintro N (⟨I, rfl⟩ | hN) f
    · exact fromFixed (M := M) hτ (hτ.2.1 (ModuleCat.of R (R ⧸ I.val))) f
    · exact fromFixed hτ hN f

lemma allowed {U : Assignment R} (hτ : InX τ) (hu : τ ≤ U) (N : ModuleCat.{u} R) :
    ModuleCat.of R (τ N) ∈ respects U :=
  fun M f => (fromFixed (M := M) hτ (hτ.2.1 N) f).trans (hu M)

lemma necessary {U : Assignment R} (hτ : InX τ) (hu : τ ≤ U) : cyclicTest U := by
  intro I
  exact ⟨(canonical hτ I).val, (canonical hτ I).property,
    allowed hτ hu (ModuleCat.of R (R ⧸ I.val))⟩

lemma greatest {U : Assignment R} (h : cyclicTest U) :
    IsGreatest {τ : Assignment R | InX τ ∧ τ ≤ U} (gen (respects U)) := by
  refine ⟨⟨detect h, ?_⟩, ?_⟩
  · intro M
    exact gen_le fun N hN f => hN M f
  · rintro τ ⟨hτ, hu⟩
    exact below (allowed hτ hu)

end OMA.TraceClass

open OMA.S_mo_330447 OMA.TraceClass

theorem OMA.solution : type_of% @OMA.S_mo_330447.main := by
  intro R _
  refine ⟨?_, fun _ _ => compareTraces, ?_⟩
  · intro τ
    constructor
    · exact fun h => ⟨_, _, presentation h⟩
    · rintro ⟨c, extra, rfl⟩
      exact anyChoice c extra
  · intro U
    refine ⟨⟨?_, fun h => ⟨_, (greatest h).1⟩⟩, greatest⟩
    rintro ⟨τ, hτ, hu⟩
    exact necessary hτ hu

end
