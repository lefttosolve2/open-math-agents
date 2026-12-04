import OMAStatements.S_arxiv_2607_19172

open OMA.S_arxiv_2607_19172

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_19172.main := by
  intro F S _ _ _ h A
  dsimp only
  let L := leftMul h
  have hL (a b : S) : L a b = a*b := rfl
  have hAt1 : L (A 1) = A → A = L (A 1) := Eq.symm
  have hleft : (∀ b, A.comp (L b) ∈ Set.range L) ↔
      ∃ a, A = L a ∧ ∀ b c, a*(b*c)=(a*b)*c := by
    constructor
    · intro ha
      obtain ⟨a,ha1⟩ := ha 1
      have hA : A = L a := by
        apply LinearMap.ext
        intro c
        have hc := DFunLike.congr_fun ha1 c
        simpa [LinearMap.comp_apply,hL] using hc.symm
      refine ⟨a,hA,?_⟩
      intro b c
      obtain ⟨m,hm⟩ := ha b
      have hb := DFunLike.congr_fun hm 1
      simp [LinearMap.comp_apply,hA,hL] at hb
      have hc := DFunLike.congr_fun hm c
      simpa [LinearMap.comp_apply,hA,hL,hb] using hc.symm
    · rintro ⟨a,rfl,ha⟩ b
      exact ⟨a*b,LinearMap.ext fun c => (ha b c).symm⟩
  have hmiddle : (∀ b, (L b).comp A ∈ Set.range L) ↔
      ∃ a, A = L a ∧ ∀ b c, b*(a*c)=(b*a)*c := by
    constructor
    · intro ha
      obtain ⟨a,h⟩ := ha 1
      have hA : A = L a := by
        apply LinearMap.ext
        intro c
        have hc := DFunLike.congr_fun h c
        simpa [LinearMap.comp_apply,hL] using hc.symm
      refine ⟨a,hA,?_⟩
      intro b c
      obtain ⟨m,hm⟩ := ha b
      have hb := DFunLike.congr_fun hm 1
      simp [LinearMap.comp_apply,hA,hL] at hb
      have hc := DFunLike.congr_fun hm c
      simpa [LinearMap.comp_apply,hA,hL,hb] using hc.symm
    · rintro ⟨a,rfl,ha⟩ b
      exact ⟨b*a,LinearMap.ext fun c => (ha b c).symm⟩
  have hright : (∀ b, A.comp (L b) = (L b).comp A) ↔
      ∃ a, (∀ b, A b=b*a) ∧ ∀ b c, b*(c*a)=(b*c)*a := by
    constructor
    · intro hA
      have he (b : S) : A b=b*A 1 := by
        simpa [LinearMap.comp_apply,hL] using DFunLike.congr_fun (hA b) 1
      refine ⟨A 1,he,?_⟩
      intro b c
      have hh := (DFunLike.congr_fun (hA b) c).symm
      change b * A c = A (b*c) at hh
      rw [he c,he (b*c)] at hh
      exact hh
    · rintro ⟨a,ha,hAssoc⟩ b
      apply LinearMap.ext
      intro c
      simpa [LinearMap.comp_apply,hL,ha] using (hAssoc b c).symm
  refine ⟨hleft,hmiddle,hright,?_⟩
  constructor
  · rintro ⟨hl,hr⟩
    obtain ⟨a,hA,hLa⟩ := hleft.mp hl
    obtain ⟨b,hB,hRa⟩ := hright.mp hr
    have ha : a=b := by
      have hh := DFunLike.congr_fun hA 1
      simp [hL,hB] at hh
      exact hh.symm
    subst b
    have hc (z : S) : a*z=z*a := by
      calc
        _ = A z := (DFunLike.congr_fun hA z).symm
        _ = _ := hB z
    have hmid : ∀ b, (L b).comp A ∈ Set.range L := by
      intro b
      rw [← hr]
      exact hl b
    obtain ⟨d,hd,hda⟩ := hmiddle.mp hmid
    have had : a=d := by
      have he := DFunLike.congr_fun (hA.symm.trans hd) 1
      simpa [hL] using he
    subst d
    exact ⟨a,hA,hc,hLa,hda,hRa⟩
  · rintro ⟨a,hA,hc,hl,hm,hr⟩
    exact ⟨hleft.mpr ⟨a,hA,hl⟩,hright.mpr ⟨a,fun b => by rw [hA,hL,hc],hr⟩⟩
