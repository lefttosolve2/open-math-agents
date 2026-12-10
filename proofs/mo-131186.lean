import OMAStatements.S_mo_131186

namespace OMA.P_mo_131186

open OMA.S_mo_131186

private lemma neg_add_cancel_ab {A : Type} (G : AbGroupData A) (hG : IsAbGroup G) (x : A) :
    G.add (G.neg x) x = G.zero := by
  rw [hG.2.2.2.1, hG.2.2.2.2]

private lemma neg_unique_ab {A : Type} (G : AbGroupData A) (hG : IsAbGroup G) (x y : A)
    (h : G.add x y = G.zero) : y = G.neg x := by
  have h1 : G.add (G.neg x) (G.add x y) = G.add (G.neg x) G.zero := congrArg (G.add (G.neg x)) h
  rw [← hG.1, neg_add_cancel_ab G hG x, hG.2.1, hG.2.2.1] at h1
  exact h1

private lemma neg_zero_ab {A : Type} (G : AbGroupData A) (hG : IsAbGroup G) :
    G.neg G.zero = G.zero := by
  symm
  exact neg_unique_ab G hG G.zero G.zero (hG.2.1 G.zero)

private lemma neg_add_ab {A : Type} (G : AbGroupData A) (hG : IsAbGroup G) (x y : A) :
    G.neg (G.add x y) = G.add (G.neg x) (G.neg y) := by
  symm
  apply neg_unique_ab G hG (G.add x y)
  calc G.add (G.add x y) (G.add (G.neg x) (G.neg y))
      = G.add x (G.add y (G.add (G.neg x) (G.neg y))) := by rw [hG.1]
    _ = G.add x (G.add (G.neg x) (G.add y (G.neg y))) := by
        rw [← hG.1 y (G.neg x) (G.neg y), hG.2.2.2.1 y (G.neg x), hG.1]
    _ = G.add x (G.add (G.neg x) G.zero) := by rw [hG.2.2.2.2 y]
    _ = G.add x (G.neg x) := by rw [hG.2.2.1]
    _ = G.zero := hG.2.2.2.2 x

private lemma sub_eq_zero_iff_ab {A : Type} (G : AbGroupData A) (hG : IsAbGroup G) (x y : A) :
    G.add x (G.neg y) = G.zero ↔ x = y := by
  constructor
  · intro h
    have h1 : G.add (G.add x (G.neg y)) y = G.add G.zero y := congrArg (fun t => G.add t y) h
    rw [hG.1, neg_add_cancel_ab G hG y, hG.2.2.1, hG.2.1] at h1
    exact h1
  · intro h
    rw [h, hG.2.2.2.2]

private lemma add_right_cancel_zero_ab {A : Type} (G : AbGroupData A) (hG : IsAbGroup G) (a b : A) :
    G.add a b = b ↔ a = G.zero := by
  constructor
  · intro h
    have h1 : G.add (G.add a b) (G.neg b) = G.add b (G.neg b) := congrArg (fun t => G.add t (G.neg b)) h
    rw [hG.1, hG.2.2.2.2, hG.2.2.1] at h1
    exact h1
  · intro h
    rw [h, hG.2.1]

private lemma langMap_hom {A : Type} (G : AbGroupData A) (fr : A → A)
    (hG : IsAbGroup G) (hFr : IsGroupHom G G fr) :
    IsGroupHom G G (langMap G fr) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold langMap
    rw [hFr.1, neg_zero_ab G hG, hG.2.1]
  · intro x y
    unfold langMap
    rw [hFr.2.1 x y, neg_add_ab G hG x y]
    calc G.add (G.add (fr x) (fr y)) (G.add (G.neg x) (G.neg y))
        = G.add (fr x) (G.add (fr y) (G.add (G.neg x) (G.neg y))) := by rw [hG.1]
      _ = G.add (fr x) (G.add (G.neg x) (G.add (fr y) (G.neg y))) := by
          rw [← hG.1 (fr y) (G.neg x) (G.neg y), hG.2.2.2.1 (fr y) (G.neg x), hG.1]
      _ = G.add (G.add (fr x) (G.neg x)) (G.add (fr y) (G.neg y)) := by rw [← hG.1]
  · intro x
    unfold langMap
    rw [hFr.2.2 x, neg_add_ab G hG (fr x) (G.neg x)]

private lemma part1_all {H G : Type} (GH : AbGroupData H) (GG : AbGroupData G)
    (d : H → G) (frH : H → H) (frG : G → G)
    (hGH : IsAbGroup GH) (hGG : IsAbGroup GG)
    (hd : IsGroupHom GH GG d) (hfrH : IsGroupHom GH GH frH) (hfrG : IsGroupHom GG GG frG)
    (hcomm : ∀ u : H, d (frH u) = frG (d u)) :
    (IsGroupHom GH GH (langMap GH frH) ∧
      IsGroupHom GG GG (langMap GG frG) ∧
      (∀ u : H, d (langMap GH frH u) = langMap GG frG (d u))) ∧
    ((∀ obj : G × H, HofibMor GH GG d frH obj obj GH.zero) ∧
      (∀ a b c : G × H, ∀ u v : H,
        HofibMor GH GG d frH a b u → HofibMor GH GG d frH b c v →
        HofibMor GH GG d frH a c (GH.add v u)) ∧
      (∀ a b : G × H, ∀ u : H,
        HofibMor GH GG d frH a b u → HofibMor GH GG d frH b a (GH.neg u))) ∧
    (∀ u : H, HofibMor GH GG d frH (GG.zero, GH.zero) (GG.zero, GH.zero) u ↔
      d u = GG.zero ∧ frH u = u) ∧
    ((∀ u : H, d u = GG.zero) → (∀ β : H, ∃ u : H, langMap GH frH u = β) →
      (∀ obj : G × H, HofibObj GG d frG obj ↔ frG obj.1 = obj.1) ∧
      (∀ a b : G × H, (∃ u : H, HofibMor GH GG d frH a b u) ↔ a.1 = b.1) ∧
      (∀ obj : G × H, ∀ u : H, HofibMor GH GG d frH obj obj u ↔ frH u = u)) := by
  have hLH : IsGroupHom GH GH (langMap GH frH) := langMap_hom GH frH hGH hfrH
  have hLG : IsGroupHom GG GG (langMap GG frG) := langMap_hom GG frG hGG hfrG
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨hLH, hLG, ?_⟩
    intro u
    unfold langMap
    rw [hd.2.1, hcomm u, hd.2.2]
  · refine ⟨?_, ?_, ?_⟩
    · intro obj
      unfold HofibMor
      rw [hd.1, hLH.1, hGG.2.1, hGH.2.1]
      exact ⟨rfl, rfl⟩
    · intro a b c u v hu hv
      unfold HofibMor at hu hv ⊢
      constructor
      · rw [hd.2.1, hGG.1, hu.1, hv.1]
      · rw [hLH.2.1, hGH.1, hu.2, hv.2]
    · intro a b u hu
      unfold HofibMor at hu ⊢
      constructor
      · rw [hd.2.2, ← hu.1, ← hGG.1, neg_add_cancel_ab GG hGG (d u), hGG.2.1]
      · rw [hLH.2.2, ← hu.2, ← hGH.1, neg_add_cancel_ab GH hGH (langMap GH frH u), hGH.2.1]
  · intro u
    unfold HofibMor
    dsimp only
    rw [hGG.2.2.1, hGH.2.2.1]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (sub_eq_zero_iff_ab GH hGH (frH u) u).mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (sub_eq_zero_iff_ab GH hGH (frH u) u).mpr h2⟩
  · intro hd0 hsurj
    refine ⟨?_, ?_, ?_⟩
    · intro obj
      unfold HofibObj
      rw [hd0 obj.2, hGG.2.1]
      exact sub_eq_zero_iff_ab GG hGG (frG obj.1) obj.1
    · intro a b
      constructor
      · rintro ⟨u, hu⟩
        unfold HofibMor at hu
        rw [hd0 u, hGG.2.1] at hu
        exact hu.1
      · intro hab
        rcases hsurj (GH.add b.2 (GH.neg a.2)) with ⟨u, hu⟩
        refine ⟨u, ?_⟩
        unfold HofibMor
        constructor
        · rw [hd0 u, hGG.2.1, hab]
        · rw [hu, hGH.1, neg_add_cancel_ab GH hGH a.2, hGH.2.2.1]
    · intro obj u
      unfold HofibMor
      rw [hd0 u, hGG.2.1]
      constructor
      · intro h
        have h0 := (add_right_cancel_zero_ab GH hGH (langMap GH frH u) obj.2).mp h.2
        exact (sub_eq_zero_iff_ab GH hGH (frH u) u).mp h0
      · intro h
        refine ⟨rfl, ?_⟩
        have h0 : langMap GH frH u = GH.zero := (sub_eq_zero_iff_ab GH hGH (frH u) u).mpr h
        rw [h0, hGH.2.1]

end OMA.P_mo_131186

open OMA.S_mo_131186 OMA.P_mo_131186 in
theorem OMA.solution : type_of% @OMA.S_mo_131186.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro H G GH GG d frH frG hGH hGG hd hfrH hfrG hcomm
    exact part1_all GH GG d frH frG hGH hGG hd hfrH hfrG hcomm
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨a, b⟩; revert a b; decide
    · rintro ⟨a, b⟩; revert a b; decide
    · rintro ⟨a, b⟩; revert a b; decide
    · decide
    · have hiff : ∀ a b : Fin 3, (a, b) ≠ (0, 0) →
          ((∃ c d : Fin 3, (c, d) ≠ (0, 0) ∧ f9Lang (c, d) = (a, b)) ↔
            f9Mul (a, b) (f9Fr (a, b)) = (1, 0)) := by decide
      rintro ⟨a, b⟩ hne
      constructor
      · rintro ⟨⟨c, d⟩, hcd⟩
        exact (hiff a b hne).mp ⟨c, d, hcd⟩
      · intro hnm
        rcases (hiff a b hne).mpr hnm with ⟨c, d, hcd⟩
        exact ⟨(c, d), hcd⟩
    · decide
  · refine ⟨?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
