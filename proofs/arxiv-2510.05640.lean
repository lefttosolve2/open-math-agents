import OMAStatements.S_arxiv_2510_05640
import Mathlib

-- Credit: @Oceanswave
-- Above a matched point there is a second cover two levels up, chosen to
-- miss its unique neighbor. Above a crown point there are two immediate
-- neighbors. Reversing the levels supplies the lower-cover argument.
open OMA.S_arxiv_2510_05640
namespace CrownSection
private lemma rises {n c} {x y : Point n} (h : sectionLT c x y) : x.1.val < y.1.val := by
  rcases h with h|⟨h,_⟩ <;> omega

private lemma consecutive {n c} {x y : Point n} (h : x.1.val+1=y.1.val)
    (e : if c x.1.val then x.2≠y.2 else x.2=y.2) : Covers c x y := by
  refine ⟨Or.inr ⟨h,e⟩,?_⟩
  rintro ⟨z,hz,hy⟩
  have := rises hz;have := rises hy;omega

private theorem upper {n} (c : ℕ → Bool) (last : c (n-1)=true) (x : Point n) :
    ¬ ∃! y, Covers c x y := by
  rintro ⟨y,hy,unique⟩
  have lt := rises hy.1
  have hx := x.1.isLt
  have hy' := y.1.isLt
  let a : Fin (n+1) := ⟨x.1.val+1,by omega⟩
  by_cases crown : c x.1.val=true
  · obtain ⟨i,j,hi,hj,ne⟩ : ∃ i j : Fin 3, x.2≠i ∧ x.2≠j ∧ i≠j := by
      generalize x.2=t;fin_cases t <;> decide
    have one : Covers c x (a,i) := consecutive (by rfl) (by simpa [crown] using hi)
    have two : Covers c x (a,j) := consecutive (by rfl) (by simpa [crown] using hj)
    exact ne (congrArg Prod.snd ((unique _ one).trans (unique _ two).symm))
  · have first : Covers c x (a,x.2) := consecutive (by rfl) (by simp [crown])
    have avail : x.1.val+2 ≤ n := by
      by_contra! small;have he : x.1.val=n-1 := by omega
      exact crown (he ▸ last)
    let b : Fin (n+1) := ⟨x.1.val+2,by omega⟩
    obtain ⟨j,hj⟩ : ∃ j : Fin 3, ¬ (if c a.val then x.2≠j else x.2=j) := by
      cases h : c a.val
      · generalize x.2=t;fin_cases t <;> decide
      · exact ⟨x.2,by simp⟩
    have second : Covers c x (b,j) := by
      refine ⟨Or.inl (by rfl),?_⟩
      rintro ⟨z,hz,he⟩
      have rz := rises hz
      have re := rises he
      change z.1.val < x.1.val+2 at re
      have eqz : z.1.val=a.val := by dsimp [a];omega
      have label : z.2=x.2 := by
        rcases hz with far|⟨_,hu⟩
        · omega
        · simpa [crown,eq_comm] using hu
      rcases he with far|⟨_,hu⟩
      · change z.1.val+2 ≤ x.1.val+2 at far;omega
      · exact hj (by simpa only [eqz,label] using hu)
    have eqn := congrArg (fun w : Point n => w.1.val) ((unique _ first).trans (unique _ second).symm)
    change x.1.val+1=x.1.val+2 at eqn;omega

private def flip {n} (x : Point n) : Point n := (x.1.rev,x.2)
private lemma flip_flip {n} (x : Point n) : flip (flip x)=x := by simp [flip]
private lemma flip_lt {n} (c : ℕ → Bool) (x y : Point n) :
    sectionLT (fun k => c (n-1-k)) (flip y) (flip x) ↔ sectionLT c x y := by
  have hx := x.1.isLt;have hy := y.1.isLt
  simp only [sectionLT,flip,Fin.val_rev]
  constructor
  · rintro (far|⟨h,e⟩)
    · left;omega
    · refine Or.inr ⟨by omega,?_⟩
      have idx : n-1-(flip y).1.val=x.1.val := by simp only [flip,Fin.val_rev];omega
      change (if c (n-1-(flip y).1.val) then y.2≠x.2 else y.2=x.2) at e
      rw [idx] at e
      split at e <;> split <;> simp_all only [Bool.not_eq_true] <;> tauto
  · rintro (far|⟨h,e⟩)
    · left;omega
    · refine Or.inr ⟨by omega,?_⟩
      change if c (n-1-(flip y).1.val) then y.2≠x.2 else y.2=x.2
      have idx : n-1-(flip y).1.val=x.1.val := by simp only [flip,Fin.val_rev];omega
      rw [idx]
      cases hc : c x.1.val <;> simp only [hc,if_true,if_false,Bool.false_eq_true] at e ⊢ <;> tauto

private lemma flip_covers {n} (c : ℕ → Bool) (x y : Point n) :
    Covers (fun k => c (n-1-k)) (flip y) (flip x) ↔ Covers c x y := by
  unfold Covers;rw [flip_lt]
  constructor
  · rintro ⟨h,hn⟩;refine ⟨h,?_⟩
    rintro ⟨z,hz,he⟩;exact hn ⟨flip z,(flip_lt c z y).mpr he,(flip_lt c x z).mpr hz⟩
  · rintro ⟨h,hn⟩;refine ⟨h,?_⟩
    rintro ⟨z,hz,he⟩
    exact hn ⟨flip z,(flip_lt c x (flip z)).mp (by simpa only [flip_flip] using he),
      (flip_lt c (flip z) y).mp (by simpa only [flip_flip] using hz)⟩
end CrownSection

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_05640.main := by
  intro n c _ first last
  refine ⟨CrownSection.upper c last,?_⟩
  intro x
  rintro ⟨y,hy,unique⟩
  apply CrownSection.upper (fun k => c (n-1-k)) (by simpa using first) (CrownSection.flip x)
  refine ⟨CrownSection.flip y,(CrownSection.flip_covers c y x).mpr hy,?_⟩
  intro z hz
  have orig : Covers c (CrownSection.flip z) x :=
    (CrownSection.flip_covers _ _ _).mp (by simpa only [CrownSection.flip_flip] using hz)
  simpa only [CrownSection.flip_flip] using congrArg CrownSection.flip (unique _ orig)
