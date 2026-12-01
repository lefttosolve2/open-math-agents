import OMAStatements.S_mo_485989
open OMA.S_mo_485989
open scoped Pointwise
namespace Mo485989
noncomputable section
abbrev F := ZMod 2
private abbrev X (i : Fin 3) : P 3 := MvPolynomial.X i
private abbrev A := X 0 ^ 2
private abbrev B := X 1 ^ 2
private abbrev D := X 0 * X 1 + X 2 ^ 2
private abbrev S : Set (P 3) := {A,B,D}
private abbrev R := Submodule.span F S
private abbrev I := Ideal.span (R : Set (P 3))
private theorem scalar (a : F) : a = 0 ∨ a = 1 := by revert a; decide
private theorem eligible : R ≤ Submodule.span F ((linearForms 3 : Set (P 3)) * (linearForms 3 : Set (P 3))) := by
  have hx (i : Fin 3) : X i ∈ linearForms 3 := Submodule.subset_span ⟨i,rfl⟩
  have hp (i j : Fin 3) : X i * X j ∈ Submodule.span F ((linearForms 3 : Set (P 3)) * (linearForms 3 : Set (P 3))) := Submodule.subset_span (Set.mem_mul.mpr ⟨_,hx i,_,hx j,rfl⟩)
  apply Submodule.span_le.mpr
  intro p h
  rcases h with h|h|h <;> subst p
  · simpa [pow_two] using hp 0 0
  · simpa [pow_two] using hp 1 1
  · simpa [D,pow_two] using Submodule.add_mem _ (hp 0 1) (hp 2 2)
private def good (p : P 3) := (total p).coeff 0 ∈ I ∧ (total p).coeff 1 ∈ I
private theorem gadd {p q} (hp : good p) (hq : good q) : good (p+q) := by
  simpa [good] using And.intro (I.add_mem hp.1 hq.1) (I.add_mem hp.2 hq.2)
private theorem gzero : good 0 := by simp [good]
private theorem cls : closed R 1 := by
  have hi {p} (hp : p ∈ S) : p ∈ I := Ideal.subset_span (Submodule.subset_span hp : p ∈ R)
  have ha : A ∈ I := hi (by simp [S])
  have hb : B ∈ I := hi (by simp [S])
  have hd : D ∈ I := hi (by simp [S])
  have h0 (i : Fin 3) : (total (X i)).coeff 0 = X i := by simp [total,X]
  have h1 (i : Fin 3) : (total (X i)).coeff 1 = X i ^ 2 := by simp [total,X,pow_two,Polynomial.mul_coeff_zero]
  have hs (i : Fin 3) : (total (X i ^ 2)).coeff 1 = 0 := by
    rw [pow_two,map_mul,Polynomial.mul_coeff_one,h0,h1,mul_comm (X i),CharTwo.add_self_eq_zero]
  have hs0 (i : Fin 3) : (total (X i ^ 2)).coeff 0 = X i ^ 2 := by rw [pow_two,map_mul,Polynomial.mul_coeff_zero,h0]
  have gr : ∀ p ∈ R, good p := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem p h =>
      rcases h with h|h|h <;> subst p
      · exact ⟨(hs0 0).symm ▸ ha, (hs 0).symm ▸ I.zero_mem⟩
      · exact ⟨(hs0 1).symm ▸ hb, (hs 1).symm ▸ I.zero_mem⟩
      · unfold good
        simp only [D,map_add,Polynomial.coeff_add,map_mul,Polynomial.mul_coeff_zero,Polynomial.mul_coeff_one,h0,h1,hs0,hs,add_zero]
        exact ⟨hd,I.add_mem (I.mul_mem_left _ hb) (I.mul_mem_right _ ha)⟩
    | zero => exact gzero
    | add _ _ _ _ h k => exact gadd h k
    | smul a x _ h =>
      rcases scalar a with rfl|rfl
      · simpa only [zero_smul] using gzero
      · simpa only [one_smul] using h
  intro p hp
  suffices good p from this.2
  induction hp using Submodule.span_induction with
  | mem p h => exact gr p h
  | zero => exact gzero
  | add _ _ _ _ h k => exact gadd h k
  | smul a x _ h =>
    change good (a*x)
    simp only [good,map_mul,Polynomial.mul_coeff_zero,Polynomial.mul_coeff_one]
    exact ⟨I.mul_mem_left _ h.1,I.add_mem (I.mul_mem_left _ h.2) (I.mul_mem_left _ h.1)⟩
private abbrev ev (u v w : F) : P 3 →ₐ[F] F := MvPolynomial.aeval ![u,v,w]
private def L (a b c u v w : F) := a*u+b*v+c*w
private def Q (a b c u v w : F) := a*u^2+b*v^2+c*(u*v+w^2)
private theorem lin {p : P 3} (hp : p ∈ linearForms 3) : ∃ a b c, ∀ u v w, ev u v w p = L a b c u v w := by
  induction hp using Submodule.span_induction with
  | mem p h =>
    obtain ⟨i,rfl⟩ := h
    fin_cases i
    · exact ⟨1,0,0,by simp [ev,L]⟩
    · exact ⟨0,1,0,by simp [ev,L]⟩
    · exact ⟨0,0,1,by simp [ev,L]⟩
  | zero => exact ⟨0,0,0,by simp [L]⟩
  | add p q _ _ h k =>
    obtain ⟨a,b,c,h⟩ := h; obtain ⟨d,e,f,k⟩ := k
    exact ⟨a+d,b+e,c+f,by intros; rw [map_add,h,k]; unfold L; ring⟩
  | smul a p _ h =>
    rcases scalar a with rfl|rfl
    · exact ⟨0,0,0,by simp [L]⟩
    · simpa using h
private theorem quad {p : P 3} (hp : p ∈ R) : ∃ a b c, ∀ u v w, ev u v w p = Q a b c u v w := by
  induction hp using Submodule.span_induction with
  | mem p h =>
    rcases h with h|h|h <;> subst p
    · exact ⟨1,0,0,by simp [ev,Q,X]⟩
    · exact ⟨0,1,0,by simp [ev,Q,X]⟩
    · exact ⟨0,0,1,by simp [ev,Q,X]⟩
  | zero => exact ⟨0,0,0,by simp [Q]⟩
  | add p q _ _ h k =>
    obtain ⟨a,b,c,h⟩ := h; obtain ⟨d,e,f,k⟩ := k
    exact ⟨a+d,b+e,c+f,by intros; rw [map_add,h,k]; unfold Q; ring⟩
  | smul a p _ h =>
    rcases scalar a with rfl|rfl
    · exact ⟨0,0,0,by simp [Q]⟩
    · simpa using h
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem test : ∀ a b c d e f g h i : F, (∀ u v w, L a b c u v w * L d e f u v w = Q g h i u v w) → i=0 := by decide
private theorem prod {p q : P 3} (hp : p ∈ linearForms 3) (hq : q ∈ linearForms 3) (hr : p*q ∈ R) : ev 0 0 1 (p*q) = 0 := by
  obtain ⟨a,b,c,A'⟩ := lin hp
  obtain ⟨d,e,f,B'⟩ := lin hq
  obtain ⟨g,h,i,C'⟩ := quad hr
  have := test a b c d e f g h i (by intros; rw [← A',← B',← map_mul,C'])
  simp [C',Q,this]
private theorem ngen : ¬ generated R := by
  intro h
  let K := LinearMap.ker (ev 0 0 1).toLinearMap
  have hk : R ≤ K := by
    conv_lhs => rw [h]
    apply sup_le
    · apply le_trans inf_le_right
      apply Submodule.span_le.mpr
      intro r hr
      obtain ⟨p,hp,q,hq,rfl⟩ := Set.mem_mul.mp hr
      have hz := prod hp.1 hp.1 (by simpa [pow_two] using hp.2)
      change ev 0 0 1 (p*q) = 0
      rw [map_mul] at hz ⊢
      rcases mul_eq_zero.mp hz with hh|hh <;> simp [hh]
    · apply Submodule.span_le.mpr
      intro r hr
      obtain ⟨p,hp,q,hq,he⟩ := Set.mem_mul.mp hr.2
      exact he ▸ prod hp hq (he.symm ▸ hr.1)
  have hz := hk (Submodule.subset_span (by simp [S] : D ∈ S))
  change ev 0 0 1 D = 0 at hz
  simpa [ev,X,D] using hz
end
end Mo485989

theorem OMA.solution : type_of% @OMA.S_mo_485989.main := by
  intro h
  exact Mo485989.ngen ((h 3 _ Mo485989.eligible).2.mp Mo485989.cls)
