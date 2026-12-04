import OMAStatements.S_mo_477002
open OMA.S_mo_477002
open CategoryTheory

namespace OMA.Mo477002

lemma overZero (b : B) : Nonempty ((0 : B) ⟶ b) :=
  ⟨homOfLE (Fin.zero_le b)⟩

lemma cart_id_base {x y : B} (u : x ⟶ y) : IsCart (𝟭 B) u := by
  intro z v g h
  exact ⟨g, ⟨h, rfl⟩, fun w hw => hw.2⟩

lemma fib_id_base : IsFib (𝟭 B) := by
  intro y b f
  refine ⟨b, f, rfl, ?_, cart_id_base f⟩
  simp

lemma discrete_ext {C : Type} [Category C] {F G : C ⥤ D}
    (h : ∀ x, F.obj x = G.obj x) : F = G := by
  exact CategoryTheory.Functor.ext h (by intros; apply Subsingleton.elim)

lemma restriction {C : Type} [Category C] (p : C ⥤ B) (hp : IsFib p) :
    Function.Bijective (fun F : C ⥤ D => (zeroProp p).ι ⋙ F) := by
  classical
  have lifts (y : C) : ∃ (x : ZeroFiber p) (u : x.obj ⟶ y), IsCart p u := by
    by_cases h : p.obj y = 0
    · refine ⟨⟨y, h⟩, 𝟙 y, ?_⟩
      intro z v g hv
      refine ⟨v, ⟨by simp, ?_⟩, ?_⟩
      · apply Subsingleton.elim
      · intro w hw
        simpa using hw.1
    · obtain ⟨x, u, hx, _, hu⟩ := hp y 0 (overZero (p.obj y)).some
      exact ⟨⟨x, hx⟩, u, hu⟩
  choose L u hu using lifts
  have arrows {x y : C} (f : x ⟶ y) : L x ⟶ L y := by
    have g : p.obj (L x).obj ⟶ p.obj (L y).obj :=
      eqToHom ((L x).property.trans (L y).property.symm)
    exact (zeroProp p).ι.preimage
      (Classical.choose (hu y (L x).obj (u x ≫ f) g (Subsingleton.elim _ _)))
  constructor
  · intro F G h
    apply discrete_ext
    intro x
    have he := congrArg (fun H : ZeroFiber p ⥤ D => H.obj (L x)) h
    apply Discrete.ext
    exact (Discrete.eq_of_hom (F.map (u x))).symm.trans
      ((congrArg Discrete.as he).trans (Discrete.eq_of_hom (G.map (u x))))
  · intro G
    let F : C ⥤ D :=
      { obj := fun x => G.obj (L x)
        map := fun f => G.map (arrows f)
        map_id := fun _ => Subsingleton.elim _ _
        map_comp := fun _ _ => Subsingleton.elim _ _ }
    refine ⟨F, discrete_ext ?_⟩
    intro x
    apply Discrete.ext
    exact Discrete.eq_of_hom (G.map ((zeroProp p).ι.preimage (u x.obj)))

lemma empty_restriction :
    ¬ Function.Bijective (fun F : Discrete Unit ⥤ D =>
      (zeroProp ((Functor.const (Discrete Unit)).obj (1 : B))).ι ⋙ F) := by
  intro h
  let F : Discrete Unit ⥤ D := (Functor.const _).obj ⟨false⟩
  let G : Discrete Unit ⥤ D := (Functor.const _).obj ⟨true⟩
  have he : F = G := h.1 (discrete_ext (by
    intro x
    have hx : (1 : B) = 0 := x.property
    exact (by decide : (1 : B) ≠ 0) hx |>.elim))
  have hb := congrArg (fun H : Discrete Unit ⥤ D => (H.obj ⟨()⟩).as) he
  exact Bool.noConfusion hb

def project : B × B ⥤ B where
  obj x := x.1
  map f := f.1

def diagonal : B ⥤ B × B where
  obj x := (x, x)
  map f := (f, f)

lemma fib_project : IsFib project := by
  intro y b f
  refine ⟨(b, y.2), (f, 𝟙 y.2), rfl, ?_, ?_⟩
  · apply Subsingleton.elim
  · intro z v g hv
    refine ⟨(g, v.2), ⟨?_, rfl⟩, ?_⟩
    · exact Prod.ext hv (Category.comp_id _)
    · intro w hw
      apply Prod.ext hw.2
      have hh := congrArg Prod.snd hw.1
      change w.2 ≫ 𝟙 y.2 = v.2 at hh
      simpa using hh

lemma diagonal_noncart :
    ¬ IsCart project (diagonal.map (homOfLE (Fin.zero_le (1 : B)))) := by
  intro h
  let f : (0 : B) ⟶ 1 := homOfLE (Fin.zero_le (1 : B))
  obtain ⟨w, _, _⟩ := h (0, 1) (f, 𝟙 (1 : B)) (𝟙 (0 : B)) (Subsingleton.elim _ _)
  exact (by decide : ¬ (1 : B) ≤ 0) (leOfHom w.2)

end OMA.Mo477002

theorem OMA.solution : type_of% @OMA.S_mo_477002.main := by
  open OMA.Mo477002 in
  refine ⟨fun C _ p hp => restriction p hp, empty_restriction, ?_⟩
  refine ⟨B, B × B, inferInstance, inferInstance, 𝟭 B, project, diagonal,
    fib_id_base, fib_project, ?_, 0, 1, homOfLE (Fin.zero_le (1 : B)),
    cart_id_base _, diagonal_noncart⟩
  exact CategoryTheory.Functor.ext (fun _ => rfl) (by intros; apply Subsingleton.elim)
