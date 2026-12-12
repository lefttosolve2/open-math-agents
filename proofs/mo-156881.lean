import OMAStatements.S_mo_156881

/-!
Representatives can be moved from one side of a cut to another.
With two rich axes this gives a cancellative binary operation.
The third lets us realize arbitrary pairs in either order without
changing the alternative. This forces symmetry, then associativity.
-/

noncomputable section
open OMA.S_mo_156881 CategoryTheory
open scoped Classical

namespace OMA.Contours

universe u v w t
variable {D : System.{u,v}}

theorem onto (D : System.{u,v}) : Function.Surjective D.q := by
  rintro ⟨s, x, rfl⟩
  exact ⟨x, rfl⟩

theorem compare {x y : D.P} : D.q x ≤ D.q y ↔ D.R x y := by
  change D.lower x ⊆ D.lower y ↔ _
  exact ⟨fun h => h (D.refl x), fun h _ hz => D.trans hz h⟩

theorem swap (s : Set D.I) (x y : D.P) : D.mix sᶜ x y = D.mix s y x := by
  funext i
  by_cases h : i ∈ s <;> simp [System.mix, h]

theorem same (s : Set D.I) (x : D.P) : D.mix s x x = x := by
  funext i
  simp [System.mix]

theorem cl (s : Set D.I) (x y : D.P) :
    D.cut s (D.mix s x y) = D.cut s x := by
  funext i
  by_cases h : i ∈ s <;> simp [System.cut, System.mix, h]

theorem cr (s : Set D.I) (x y : D.P) :
    D.cut sᶜ (D.mix s x y) = D.cut sᶜ y := by
  rw [← swap, cl]

theorem restr {s t : Set D.I} (h : t ⊆ s) (x : D.P) :
    D.cut s (D.cut t x) = D.cut t x := by
  funext i
  by_cases hi : i ∈ t
  · simp [System.cut, System.mix, hi, h hi]
  simp [System.cut, System.mix, hi]

abbrev Rich (D : System.{u,v}) (s : Set D.I) :=
  Function.Surjective fun x => D.q (D.cut s x)

theorem larger {i : D.I} (hi : D.Full i) {s : Set D.I} (h : i ∈ s) : Rich D s := by
  intro a
  obtain ⟨x, hx⟩ := hi a
  refine ⟨D.cut {i} x, ?_⟩
  dsimp only
  rw [restr (Set.singleton_subset_iff.mpr h)]
  exact hx

theorem left_cmp (d : D.Independent) (s : Set D.I) (x y b : D.P) :
    D.q (D.mix s x b) ≤ D.q (D.mix s y b) ↔ D.q (D.cut s x) ≤ D.q (D.cut s y) := by
  rw [compare, compare]
  exact d s x y b D.base

theorem left_eq (d : D.Independent) {s : Set D.I} {x y : D.P} (b : D.P)
    (h : D.q (D.cut s x) = D.q (D.cut s y)) : D.q (D.mix s x b) = D.q (D.mix s y b) :=
  le_antisymm ((left_cmp d s _ _ _).mpr h.le) ((left_cmp d s _ _ _).mpr h.ge)

theorem right_eq (d : D.Independent) {s : Set D.I} {x y : D.P} (b : D.P)
    (h : D.q (D.cut sᶜ x) = D.q (D.cut sᶜ y)) : D.q (D.mix s b x) = D.q (D.mix s b y) := by
  rw [← swap, ← swap s y b]
  exact left_eq d b h

abbrev AtCut (D : System.{u,v}) (s : Set D.I) (a : D.V → D.V → D.V) : Prop :=
  ∀ x y, D.q (D.mix s x y) = a (D.q (D.cut s x)) (D.q (D.cut sᶜ y))

theorem make (d : D.Independent) {s : Set D.I} (hs : Rich D s) (ht : Rich D sᶜ) :
    ∃ a, AtCut D s a ∧ ∀ x y z, a x z ≤ a y z ↔ x ≤ y := by
  choose p hp using hs
  choose q hq using ht
  let a (x y : D.V) := D.q (D.mix s (p x) (q y))
  refine ⟨a, ?_, ?_⟩
  · intro x y
    exact (left_eq d y (hp _).symm).trans (right_eq d _ (hq _).symm)
  intro x y z
  dsimp only at hp
  unfold a
  rw [left_cmp d, hp, hp]

variable {i j k : D.I} {a : D.V → D.V → D.V}

/-- On any cut, the side containing i can stand in for axis i. -/
theorem orient (d : D.Independent) (hi : D.Full i) (ha : AtCut D {i} a)
    {s : Set D.I} (h : i ∈ s) (x : D.P) :
    D.q x = a (D.q (D.cut s x)) (D.q (D.cut sᶜ x)) := by
  obtain ⟨b, hb⟩ := hi (D.q (D.cut s x))
  dsimp only at hb
  have e : D.q (D.cut s (D.cut {i} b)) = D.q (D.cut s x) := by
    rw [restr (Set.singleton_subset_iff.mpr h)]
    exact hb
  have eq : D.mix s (D.cut {i} b) x = D.mix {i} b (D.cut sᶜ x) := by
    funext l
    by_cases hl : l = i
    · subst l
      simp [System.mix, System.cut, h]
    by_cases hl' : l ∈ s <;> simp [System.mix, System.cut, hl, hl']
  have hs : sᶜ ⊆ ({i} : Set D.I)ᶜ := Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr h)
  calc
    D.q x = D.q (D.mix s (D.cut {i} b) x) := by simpa only [same] using (left_eq d x e).symm
    _ = _ := by rw [eq, ha, restr hs, hb]

theorem symmetric (d : D.Independent) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : D.Full i) (hj : D.Full j) (hk : D.Full k) (ha : AtCut D {i} a)
    (u v : D.V) : a u v = a v u := by
  obtain ⟨b, hb⟩ := hj u
  obtain ⟨c, hc⟩ := hk v
  dsimp only at hb hc
  let x := D.mix {j} b (D.cut {k} c)
  have l : D.cut {j}ᶜ x = D.cut {k} c := by
    unfold x
    rw [cr, restr (Set.singleton_subset_iff.mpr (show k ∈ ({j} : Set D.I)ᶜ from hjk.symm))]
  have r : D.cut {k}ᶜ x = D.cut {j} b := by
    funext t
    by_cases h : t = j
    · subst t
      simp [x, System.mix, System.cut, hjk]
    by_cases ht : t = k <;> simp [x, System.mix, System.cut, h, ht, hjk.symm]
  have e : D.cut {k} x = D.cut {k} c := by
    funext t
    by_cases ht : t = k
    · subst t
      simp [x, System.mix, System.cut, hjk.symm]
    simp [x, System.mix, System.cut, ht]
  have h := orient d hi ha (s := {k}ᶜ) hik x
  have h' := orient d hi ha (s := {j}ᶜ) hij x
  rw [compl_compl, r, e, hb, hc] at h
  rw [compl_compl, l, show D.cut {j} x = D.cut {j} b from cl _ _ _, hb, hc] at h'
  exact h.symm.trans h'

abbrev Split (D : System.{u,v}) (a : D.V → D.V → D.V) : Prop :=
  ∀ (s : Set D.I) x, D.q x = a (D.q (D.cut s x)) (D.q (D.cut sᶜ x))

theorem associative (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : D.Full i) (hj : D.Full j) (hk : D.Full k) (hs : Split D a)
    (u v w : D.V) : a (a u v) w = a u (a v w) := by
  obtain ⟨b, hb⟩ := hi u
  obtain ⟨c, hc⟩ := hj v
  obtain ⟨d, hd⟩ := hk w
  dsimp only at hb hc hd
  let x := D.mix {i} b (D.mix {j} c (D.cut {k} d))
  have e : D.cut {i} (D.cut {k}ᶜ x) = D.cut {i} b ∧
      D.cut {i}ᶜ (D.cut {k}ᶜ x) = D.cut {j} c ∧
      D.cut {k} x = D.cut {k} d ∧
      D.cut {j} (D.cut {i}ᶜ x) = D.cut {j} c ∧
      D.cut {j}ᶜ (D.cut {i}ᶜ x) = D.cut {k} d := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals
      funext t
      by_cases ti : t = i
      · subst t
        simp [System.cut, System.mix, x, hij, hik]
      by_cases tj : t = j
      · subst t
        simp [System.cut, System.mix, x, hij.symm, hjk]
      by_cases tk : t = k
      · subst t
        simp [System.cut, System.mix, x, hik.symm, hjk.symm]
      simp [System.cut, System.mix, x, ti, tj, tk]
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := e
  have h := hs {k}ᶜ x
  rw [compl_compl, hs {i} (D.cut {k}ᶜ x), e₁, e₂, e₃, hb, hc, hd] at h
  have h' := hs {i} x
  rw [hs {j} (D.cut {i}ᶜ x), e₄, e₅, show D.cut {i} x = D.cut {i} b from cl _ _ _, hb, hc, hd] at h'
  exact h.symm.trans h'

theorem unique (ht : D.Three) {a b : D.V → D.V → D.V}
    (ha : Split D a) (hb : Split D b) : a = b := by
  obtain ⟨i,j,k,hij,_,_,hi,hj,_⟩ := ht
  have hc := larger hj (s := {i}ᶜ) hij.symm
  funext u v
  obtain ⟨x, hx⟩ := hi u
  obtain ⟨y, hy⟩ := hc v
  dsimp only at hx hy
  have h := (ha {i} (D.mix {i} x y)).symm.trans (hb {i} _)
  rwa [cl, cr, hx, hy] at h

theorem law (ht : D.Three) : D.Independent ↔ ∃! a, D.Law a := by
  constructor
  · intro d
    obtain ⟨i,j,k,hij,hik,hjk,hi,hj,hk⟩ := ht
    obtain ⟨a, ha, trans⟩ := make d (s := {i}) hi (larger hj hij.symm)
    have sym := symmetric d hij hik hjk hi hj hk ha
    have hs : Split D a := by
      intro s x
      by_cases h : i ∈ s
      · exact orient d hi ha h x
      have e := orient d hi ha (s := sᶜ) h x
      rw [compl_compl, sym] at e
      exact e
    have unit : ∀ x, a (D.q D.base) x = x := by
      intro u
      obtain ⟨x, rfl⟩ := onto D u
      have e := hs ∅ x
      have l : D.cut ∅ x = D.base := by funext t; simp [System.cut, System.mix]
      have r : D.cut (∅ : Set D.I)ᶜ x = x := by funext t; simp [System.cut, System.mix]
      rw [l,r] at e
      exact e.symm
    exact ⟨a, ⟨unit, sym, associative hij hik hjk hi hj hk hs, trans, hs⟩,
      fun _ hb => unique ⟨i,j,k,hij,hik,hjk,hi,hj,hk⟩ hb.split hs⟩
  rintro ⟨a, ha, _⟩ s x y b c
  have h (z : D.P) : D.R (D.mix s x z) (D.mix s y z) ↔ D.q (D.cut s x) ≤ D.q (D.cut s y) := by
    rw [← compare, ha.split s (D.mix s x z), ha.split s (D.mix s y z), cl, cl, cr, cr, ha.translate]
  exact (h b).trans (h c).symm

theorem universal (ht : D.Three) (ha : D.Law a) : D.Universal.{u,v,w} a := by
  intro A inst e add r hr hr₀ split
  choose p hp using onto D
  let h : D.V → A := fun x => r (p x)
  have hq (x : D.P) : h (D.q x) = r x :=
    le_antisymm (hr _ _ (compare.mp (hp _).le)) (hr _ _ (compare.mp (hp _).ge))
  refine ⟨h, ⟨?_, (hq _).trans hr₀, ?_, hq, ?_⟩, ?_⟩
  · intro x y hxy
    apply hr
    exact compare.mp (by rwa [hp, hp])
  · intro x y
    obtain ⟨i,j,k,hij,_,_,hi,hj,_⟩ := ht
    obtain ⟨b, hb⟩ := hi x
    obtain ⟨c, hc⟩ := larger hj (s := {i}ᶜ) hij.symm y
    dsimp only at hb hc
    have eq := ha.split {i} (D.mix {i} b c)
    rw [cl, cr, hb, hc] at eq
    rw [← eq, hq, split {i}, cl, cr, ← hq (D.cut {i} b), ← hq (D.cut {i}ᶜ c), hb, hc]
  · constructor
    · intro inj x y hxy
      apply inj
      rwa [hq, hq]
    intro H x y hxy
    obtain ⟨b, rfl⟩ := onto D x
    obtain ⟨c, rfl⟩ := onto D y
    exact H b c (by rwa [hq, hq] at hxy)
  intro g hg
  funext x
  obtain ⟨b, rfl⟩ := onto D x
  exact (hg.2.2.2.1 b).trans (hq b).symm

theorem arrow {E : System.{u,v}} {b : E.V → E.V → E.V} (ht : D.Three)
    (ha : D.Law a) (hb : E.Law b) {f : D.P → E.P} (hf : D.Arrow E f) :
    ∃ h : D.V → E.V, Monotone h ∧ h (D.q D.base) = E.q E.base ∧
      (∀ x y, h (a x y) = b (h x) (h y)) ∧ ∀ x, h (D.q x) = E.q (f x) := by
  have sp (s : Set D.I) (x : D.P) :
      E.q (f x) = b (E.q (f (D.cut s x))) (E.q (f (D.cut sᶜ x))) := by
    obtain ⟨t, ht⟩ := hf.2.2 s
    unfold System.cut
    rw [swap, ht, ht, hf.2.1, ← swap t (f x) E.base]
    exact hb.split t (f x)
  obtain ⟨h, ⟨hm, he, hplus, hq, _⟩, _⟩ := universal ht ha (E.q E.base) b (fun x => E.q (f x))
    (fun x y h => compare.mpr (hf.1 x y h)) (congrArg E.q hf.2.1) sp
  exact ⟨h, hm, he, hplus, hq⟩

theorem functorial {C : Type t} [Category.{w} C] (B : Diagram.{u,v,w,t} C)
    (b : ∀ i, (B.obj i).V → (B.obj i).V → (B.obj i).V)
    (ht : ∀ i, (B.obj i).Three) (hb : ∀ i, (B.obj i).Law (b i)) :
    ∃! h, Natural B b h := by
  choose H hH using fun (i j : C) (f : i ⟶ j) =>
    arrow (ht i) (hb i) (hb j) (B.good f)
  refine ⟨fun {i j} => H i j, ⟨?_, ?_, fun {i j} f => hH i j f⟩, ?_⟩
  · intro i x
    obtain ⟨p, rfl⟩ := onto (B.obj i) x
    change H i i (𝟙 i) _ = _
    rw [(hH i i (𝟙 i)).2.2.2, B.ident]
  · intro i j k f g x
    obtain ⟨p, rfl⟩ := onto (B.obj i) x
    change H i k _ _ = H j k g (H i j f _)
    rw [(hH i k (f ≫ g)).2.2.2, (hH i j f).2.2.2, (hH j k g).2.2.2, B.comp]
  intro G hG
  funext i j f x
  obtain ⟨p, rfl⟩ := onto (B.obj i) x
  exact ((hG.2.2 f).2.2.2 p).trans ((hH i j f).2.2.2 p).symm

theorem increasing (x : ℝ) : StrictMono (two x) := by
  intro a b h
  exact add_lt_add_of_lt_of_le (add_lt_add_right h x)
    (max_le_max le_rfl (min_le_min le_rfl h.le))

theorem full (x : ℝ) : Function.Surjective (two x) := by
  intro t
  have hc : Continuous (two x) := by unfold two; fun_prop
  have h : t - x - max 0 x ≤ t - x := sub_le_self _ (le_max_left _ _)
  have hm : t ∈ Set.Icc (two x (t-x-max 0 x)) (two x (t-x)) := by
    unfold two
    constructor
    · linarith [max_le_max (le_refl (0 : ℝ)) (min_le_left x (t-x-max 0 x))]
    · linarith [le_max_left (0 : ℝ) (min x (t-x))]
  obtain ⟨y, _, hy⟩ := intermediate_value_Icc h hc.continuousOn hm
  exact ⟨y, hy⟩

theorem impossible {A : Type w} [AddCancelCommMonoid A] (f g : ℝ → A) :
    ¬ ∀ x y z t, two x y = two z t ↔ f x + g y = f z + g t := by
  intro h
  have a := (h 0 3 1 1).mp (by norm_num [two])
  have b := (h 1 5 2 3).mp (by norm_num [two])
  have bad := (h 0 5 2 1).mpr (by
    apply add_right_cancel (b := g 3)
    calc
      f 0 + g 5 + g 3 = f 0 + g 3 + g 5 := by ac_rfl
      _ = f 1 + g 5 + g 1 := by rw [a]; ac_rfl
      _ = f 2 + g 1 + g 3 := by rw [b]; ac_rfl)
  norm_num [two] at bad

end OMA.Contours

open OMA.Contours

theorem OMA.solution : type_of% @OMA.S_mo_156881.main := by
  refine ⟨fun _ ht => ⟨law ht, fun _ ha => universal ht ha⟩, functorial,
    by unfold two; fun_prop, ?_, impossible⟩
  intro x
  have e : (fun y => two y x) = two x := by
    funext y
    simp only [two, add_comm y x, min_comm y x]
  rw [e]
  exact ⟨increasing x, full x, increasing x, full x⟩

end
