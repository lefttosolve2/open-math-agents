import OMAStatements.S_arxiv_2510_05640

open OMA.S_arxiv_2510_05640

namespace OMA.X_arxiv_2510_05640

theorem strict {n} {c : ℕ → Bool} {x y : Point n} (h : sectionLT c x y) : x.1.val < y.1.val := by
  rcases h with h | ⟨h,_⟩ <;> omega

theorem adjacent {n} {c : ℕ → Bool} {x y : Point n} (e : x.1.val + 1 = y.1.val)
    (ha : if c x.1.val then x.2 ≠ y.2 else x.2 = y.2) : Covers c x y := by
  refine ⟨Or.inr ⟨e,ha⟩,?_⟩
  rintro ⟨z,h1,h2⟩
  have := strict h1
  have := strict h2
  omega

theorem upper {n : ℕ} {c : ℕ → Bool} (hend : c (n-1) = true) (x : Point n) :
    ¬ ∃! y, Covers c x y := by
  rintro ⟨u,hu,huniq⟩
  have hxu := strict hu.1
  have hy := u.1.isLt
  let k := x.1.val
  have hk : k < n := by dsimp [k]; omega
  let y (j : Fin 3) : Point n := (⟨k+1,by omega⟩,j)
  have diff (j : Fin 3) : j ≠ j+1 ∧ j ≠ j+2 ∧ j+1 ≠ j+2 := by fin_cases j <;> decide
  cases hc : c k with
  | true =>
    have make (j : Fin 3) (hj : x.2 ≠ j) : Covers c x (y j) :=
      adjacent rfl (by simpa [hc,show x.1.val = k from rfl,y] using hj)
    have eq := (huniq _ (make _ (diff x.2).1)).trans (huniq _ (make _ (diff x.2).2.1)).symm
    exact (diff x.2).2.2 (congrArg Prod.snd eq)
  | false =>
    have hn : k+2≤n := by
      by_contra! hh
      have e : k=n-1 := by omega
      rw [e,hend] at hc
      contradiction
    let j := if c (k+1) then x.2 else x.2+1
    let z : Point n := (⟨k+2,by omega⟩,j)
    have cy : Covers c x (y x.2) := adjacent rfl (by simp [hc,show x.1.val=k from rfl,y])
    have cz : Covers c x z := by
      refine ⟨Or.inl le_rfl,?_⟩
      rintro ⟨v,h1,h2⟩
      have e1 := strict h1
      have e2 := strict h2
      have ev : v.1.val = k+1 := by change v.1.val < k+2 at e2; change k < v.1.val at e1; omega
      have lab : x.2=v.2 := by
        rcases h1 with hh | ⟨_,hh⟩
        · change k+2 ≤ v.1.val at hh; omega
        · simpa [show x.1.val=k from rfl,hc] using hh
      rcases h2 with hh | ⟨_,hh⟩
      · change v.1.val+2≤k+2 at hh; omega
      · cases hnext : c (k+1) <;> simp [ev,hnext,z,j,← lab,(diff x.2).1] at hh
    have e := congrArg (fun t : Point n => t.1.val) ((huniq _ cy).trans (huniq _ cz).symm)
    change k+1=k+2 at e
    omega

def rev {n : ℕ} (x : Point n) : Point n := (⟨n-x.1.val,by omega⟩,x.2)

theorem revrev {n} (x : Point n) : rev (rev x) = x := by
  refine Prod.ext ?_ rfl
  apply Fin.ext
  change n-(n-x.1.val)=x.1.val
  have := x.1.isLt
  omega

theorem reverseLT {n} (c : ℕ → Bool) (x y : Point n) :
    sectionLT (fun k => c (n-1-k)) (rev y) (rev x) ↔ sectionLT c x y := by
  have hx := x.1.isLt
  have hy := y.1.isLt
  unfold sectionLT rev
  dsimp only
  by_cases he : x.1.val+1=y.1.val
  · have hrev : n-y.1.val+1=n-x.1.val := by omega
    have idx : n-1-(n-y.1.val)=x.1.val := by omega
    cases h : c x.1.val <;> simp [idx,he,hrev,h,eq_comm,ne_comm] <;> omega
  · have hr : n-y.1.val+1 ≠ n-x.1.val := by omega
    simp [he,hr]
    omega

theorem reverseCovers {n} (c : ℕ → Bool) (x y : Point n) :
    Covers (fun k => c (n-1-k)) (rev y) (rev x) ↔ Covers c x y := by
  unfold Covers
  rw [reverseLT]
  have ex : (∃ z, sectionLT (fun k => c (n-1-k)) (rev y) z ∧
      sectionLT (fun k => c (n-1-k)) z (rev x)) ↔ ∃ z, sectionLT c x z ∧ sectionLT c z y := by
    constructor
    · rintro ⟨z,ha,hb⟩
      rw [← revrev z] at ha hb
      exact ⟨rev z,(reverseLT _ _ _).mp hb,(reverseLT _ _ _).mp ha⟩
    · rintro ⟨z,ha,hb⟩
      exact ⟨rev z,(reverseLT _ _ _).mpr hb,(reverseLT _ _ _).mpr ha⟩
  rw [ex]

end OMA.X_arxiv_2510_05640

open OMA.X_arxiv_2510_05640 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2510_05640.main := by
  intro n c hn h0 hn1
  refine ⟨upper hn1,?_⟩
  intro x h
  obtain ⟨y,hy,hu⟩ := h
  apply upper (c := fun k => c (n-1-k)) (by simpa using h0) (rev x)
  refine ⟨rev y,(reverseCovers _ _ _).mpr hy,?_⟩
  intro z hz
  rw [← revrev z] at hz
  have hh := hu _ ((reverseCovers _ _ _).mp hz)
  simpa [revrev] using congrArg rev hh
