import OMAStatements.S_arxiv_1807_09640
namespace D8D4

noncomputable def params (z : ℂ × ℂ) : ℂ × ℂ :=
  (z.1^2+z.2^2,z.1^2*z.2^2-(z.1^2+z.2^2)^2/8)

lemma left_inverse : Function.LeftInverse OMA.S_arxiv_1807_09640.inverseBaseChange OMA.S_arxiv_1807_09640.baseChange := by
  intro t
  apply Prod.ext
  · rfl
  · dsimp [OMA.S_arxiv_1807_09640.inverseBaseChange,OMA.S_arxiv_1807_09640.baseChange]
    ring

lemma factor (z : ℂ × ℂ) : OMA.S_arxiv_1807_09640.restrictedQuotient z = OMA.S_arxiv_1807_09640.baseChange (params z) := by
  apply Prod.ext
  · rfl
  apply Prod.ext
  · dsimp [OMA.S_arxiv_1807_09640.restrictedQuotient,OMA.S_arxiv_1807_09640.baseChange,params]
    ring
  apply Prod.ext
  · dsimp [OMA.S_arxiv_1807_09640.restrictedQuotient,OMA.S_arxiv_1807_09640.baseChange,params]
    ring
  · rfl

lemma params_surjective : Function.Surjective params := by
  rintro ⟨s,u⟩
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (s^2-4*(u+s^2/8)) (by decide : 0 < 2)
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq ((s+d)/2) (by decide : 0 < 2)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq ((s-d)/2) (by decide : 0 < 2)
  have hs : x^2+y^2=s := by rw [hx,hy];ring
  have hp : x^2*y^2=u+s^2/8 := by
    rw [hx,hy]
    linear_combination (-1/4:ℂ)*hd
  refine ⟨(x,y),Prod.ext hs ?_⟩
  change x^2*y^2-(x^2+y^2)^2/8=u
  rw [hs,hp]
  ring

lemma same_range : Set.range OMA.S_arxiv_1807_09640.baseChange = Set.range OMA.S_arxiv_1807_09640.restrictedQuotient := by
  ext p
  constructor
  · rintro ⟨t,rfl⟩
    obtain ⟨z,hz⟩ := params_surjective t
    exact ⟨z,(factor z).trans (congrArg OMA.S_arxiv_1807_09640.baseChange hz)⟩
  · rintro ⟨z,rfl⟩
    exact ⟨params z,(factor z).symm⟩

lemma whole : Function.LeftInverse OMA.S_arxiv_1807_09640.inverseBaseChange OMA.S_arxiv_1807_09640.baseChange ∧
    Set.range OMA.S_arxiv_1807_09640.baseChange = Set.range OMA.S_arxiv_1807_09640.restrictedQuotient := ⟨left_inverse,same_range⟩

end D8D4

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_09640.main := by
  exact D8D4.whole
