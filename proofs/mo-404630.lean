import OMAStatements.S_mo_404630
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_404630.main := by
  rintro ⟨m, hF, hS⟩
  obtain ⟨f, hf⟩ := hS (fun i => 𝟙 (m i))
  obtain ⟨i₀, hi₀⟩ := (DFinsupp.finite_support f).exists_notMem
  have hf0 : f i₀ = 0 := by
    by_contra h
    exact hi₀ h
  have hid : 𝟙 (m i₀) = 0 := by
    have h1 := congrFun hf i₀
    simp only [OMA.S_mo_404630.coproductComparison] at h1
    rw [← h1, hf0]
  have hzero : ∀ (Z : ModuleCat.{0} ℚ) (h : m i₀ ⟶ Z), h = 0 := by
    intro Z h
    rw [← Category.id_comp h, hid, Limits.zero_comp]
  let X : OMA.S_mo_404630.Families := fun _ => ModuleCat.of ℚ ℚ
  let a : X ⟶ X := fun i => 𝟙 (X i)
  let b : X ⟶ X := fun i => if i = i₀ then 0 else 𝟙 (X i)
  have hcomp : ∀ h : m ⟶ X, h ≫ a = h ≫ b := by
    intro h
    funext i
    by_cases hi : i = i₀
    · subst hi
      show h i ≫ a i = h i ≫ b i
      rw [hzero _ (h i)]
      simp
    · show h i ≫ a i = h i ≫ b i
      simp [a, b, hi]
  have hab : (coyoneda.obj (Opposite.op m)).map a = (coyoneda.obj (Opposite.op m)).map b := by
    ext h
    simpa using hcomp h
  have hab' : a = b := hF.map_injective hab
  have h1 : a i₀ = b i₀ := congrFun hab' i₀
  simp only [a, b, if_true] at h1
  have h2 := congrArg (fun φ => φ.hom (1 : ℚ)) h1
  simp [X] at h2
