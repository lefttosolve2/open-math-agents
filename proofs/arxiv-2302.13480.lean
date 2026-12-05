import OMAStatements.S_arxiv_2302_13480
import Mathlib
open OMA.S_arxiv_2302_13480 SkewPolynomial
namespace Lowest
variable {K : Type} [Field K] [MulSemiringAction (Multiplicative ℕ) (Polynomial K)]
private lemma scale (a : Polynomial K) (P : Twisted K) (j : ℕ) : coeff (C a * P) j = a * coeff P j := by
  change (SkewMonoidAlgebra.single 1 a * P).coeff _ = _
  induction P using SkewMonoidAlgebra.induction_on with
  | zero => simp
  | single g r => by_cases h : g = Multiplicative.ofAdd j <;> simp [SkewMonoidAlgebra.single_mul_single, SkewPolynomial.coeff, Finsupp.single_apply, h]
  | add x y hx hy => simp_all [mul_add, SkewPolynomial.coeff]
private lemma bounded (P : Twisted K) : ∃ d, DegreeLE P d := by
  classical
  refine ⟨P.support.sup id, fun j hj => ?_⟩
  by_contra hn
  exact (not_le_of_gt hj) (Finset.le_sup (f := id) (by simpa using hn : j ∈ P.support))
end Lowest

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_13480.main := by
  classical
  intro K _ _ J hJ
  let A := fun d => ∃ P ∈ J, P ≠ 0 ∧ DegreeLE P d
  have ha : ∃ d, A d := by
    obtain ⟨P,hP,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
    obtain ⟨d,hd⟩ := Lowest.bounded P
    exact ⟨d,P,hP,hne,hd⟩
  let d := Nat.find ha
  have minimal : ∀ e < d, ∀ Q ∈ J, DegreeLE Q e → Q = 0 := by
    intro e he Q hQ hle
    by_contra hn
    exact Nat.find_min ha he ⟨Q,hQ,hn,hle⟩
  have vanish : ∀ Q ∈ J, DegreeLE Q d → coeff Q d = 0 → Q = 0 := by
    intro Q hQ hle hz
    by_cases hd : d = 0
    · apply SkewPolynomial.ext
      intro j
      by_cases hj : j = d
      · simp [hj,hz]
      · simpa using hle j (by omega)
    · apply minimal (d-1) (by omega) Q hQ
      intro j hj
      by_cases h : j = d
      · simpa [h] using hz
      · exact hle j (by omega)
  let I : Ideal (Polynomial K) := { carrier := {b | ∃ Q ∈ J, DegreeLE Q d ∧ coeff Q d = b}, zero_mem' := ⟨0,J.zero_mem,by simp [DegreeLE],by simp⟩, add_mem' := by
                                      rintro a b ⟨P,hP,hPd,rfl⟩ ⟨Q,hQ,hQd,rfl⟩
                                      exact ⟨P+Q,J.add_mem hP hQ,fun j hj => by simp [hPd j hj,hQd j hj],by simp⟩
                                    smul_mem' := by
                                      rintro a b ⟨Q,hQ,hQd,rfl⟩
                                      exact ⟨C a * Q,J.mul_mem_left _ hQ,fun j hj => by simp [Lowest.scale,hQd j hj],by simp [Lowest.scale]⟩ }
  let g := Submodule.IsPrincipal.generator I
  obtain ⟨P,hP,hPd,hg⟩ : ∃ P ∈ J, DegreeLE P d ∧ coeff P d = g := Submodule.IsPrincipal.generator_mem I
  have gen : ∀ Q ∈ J, DegreeLE Q d → ∃ a : Polynomial K, Q = C a * P := by
    intro Q hQ hd
    have hm : coeff Q d ∈ I := ⟨Q,hQ,hd,rfl⟩
    obtain ⟨a,ha⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp hm
    refine ⟨a,sub_eq_zero.mp (vanish _ (J.sub_mem hQ (J.mul_mem_left _ hP)) (fun j hj => by simp [Lowest.scale,hd j hj,hPd j hj]) (by simp [Lowest.scale,hg,ha,g]))⟩
  obtain ⟨R,hR,hn,hRd⟩ := Nat.find_spec ha
  have hp : coeff P d ≠ 0 := by
    intro hz
    obtain ⟨a,he⟩ := gen R hR hRd
    exact hn (by simp [he,vanish P hP hPd hz])
  refine ⟨d,P,⟨hP,hp,hPd,minimal,gen⟩,?_⟩
  rintro e Q ⟨hQ,hqe,hQe,hmin,hgen⟩
  have hed : e = d := by
    rcases lt_trichotomy e d with h|h|h
    · exact False.elim (hqe (by simp [minimal e h Q hQ hQe]))
    · exact h
    · exact False.elim (hp (by simp [hmin d h P hP hPd]))
  subst e
  obtain ⟨a,ha⟩ := gen Q hQ hQe
  obtain ⟨b,hb⟩ := hgen P hP hPd
  have hh := congrArg (fun X : Twisted K => coeff X d) (hb.trans (congrArg (fun X : Twisted K => C b * X) ha))
  simp only [Lowest.scale] at hh
  have hba : b*a = 1 := mul_right_cancel₀ hp (by rw [mul_assoc,← hh,one_mul])
  have hu : IsUnit a := IsUnit.of_mul_eq_one b (by rwa [mul_comm])
  obtain ⟨_,⟨u,rfl⟩,hu⟩ := Polynomial.isUnit_iff.mp hu
  exact ⟨rfl,u,by rwa [hu]⟩
