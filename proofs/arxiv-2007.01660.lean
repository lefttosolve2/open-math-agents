import OMAStatements.S_arxiv_2007_01660

namespace OMA.X_arxiv_2007_01660

open OMA.S_arxiv_2007_01660 Set

def zeroExtension {A C H : Type} [AddCommGroup C] {S : C → ℝ}
    (hS : S 0 = 0) {g : H → A → A} {D : Set A}
    (E : Set D) (hE : E.Nonempty) : Extension S g D where
  correctionDomain := E
  nonempty := hE
  extendedAction := fun _ => 0
  gaugeInvariant := fun _ _ _ => rfl
  correction := fun _ => 0
  delta := fun _ => 0
  agrees := fun _ => by simp [hS]

lemma zeroExtension_sum_self {A C H : Type} [AddCommGroup C] {S : C → ℝ}
    (hS : S 0 = 0) {g : H → A → A} {D : Set A}
    (E : Set D) (hE : E.Nonempty) :
    IsSum (zeroExtension (g := g) hS E hE) (zeroExtension hS E hE)
      (zeroExtension hS E hE) := by
  simp [IsSum, zeroExtension]

lemma no_embedding_of_two_points {A C H : Type} [AddCommGroup C] {S : C → ℝ}
    (hS : S 0 = 0) (conn : Set A) (g : H → A → A) (top : TopologicalSpace (Set A))
    (x y : A) (hxy : x ≠ y) : ¬ Embedding S conn g top := by
  intro h
  unfold Embedding at h
  obtain ⟨R, Γ, hR, hΓ, hact, add, mod, hinj, hpr, hadd, _⟩ := h
  let d := full conn g
  let a : d.val := ⟨x, mem_univ _⟩
  let b : d.val := ⟨y, mem_univ _⟩
  let E₀ : Set d.val := {a}
  let E₁ : Set d.val := univ
  have hE₀ : E₀.Nonempty := ⟨a, rfl⟩
  have hE₁ : E₁.Nonempty := ⟨a, mem_univ _⟩
  let z₀ : Extension S g d.val := zeroExtension hS E₀ hE₀
  let z₁ : Extension S g d.val := zeroExtension hS E₁ hE₁
  letI : AddCommGroup (Extension S g d.val) := add d
  have idempotent_is_zero (z : Extension S g d.val) (hz : IsSum z z z) : z = 0 := by
    have he : z + z = z := hadd d z z z hz
    exact add_left_cancel (by simpa only [add_zero] using he : z + z = z + 0)
  have hz₀ : z₀ = 0 := idempotent_is_zero z₀ (zeroExtension_sum_self hS E₀ hE₀)
  have hz₁ : z₁ = 0 := idempotent_is_zero z₁ (zeroExtension_sum_self hS E₁ hE₁)
  have hE : E₀ = E₁ := congrArg Extension.correctionDomain (hz₀.trans hz₁.symm)
  have hb : b ∈ E₀ := hE.symm ▸ (mem_univ b)
  have hba : b = a := hb
  exact hxy (congrArg Subtype.val hba).symm

instance circleTrivialAction : MulAction Circle ℝ where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

end OMA.X_arxiv_2007_01660

open OMA.X_arxiv_2007_01660 OMA.S_arxiv_2007_01660

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2007_01660.main) := by
  intro h
  let vertical : ℝ → Circle → ℝ → ℝ := fun a _ v => a * v
  have hconn : {a | ∀ p v, vertical a p v = v}.Nonempty := ⟨1, by simp [vertical]⟩
  have he := h Circle ℝ PUnit Circle Circle Circle ℝ ℝ ℝ (MonoidHom.id Circle)
    vertical (fun _ => 0) 0 0 Function.injective_id hconn
  exact no_embedding_of_two_points (by simp [ymtAction]) _ _ _ 0 1 zero_ne_one he
