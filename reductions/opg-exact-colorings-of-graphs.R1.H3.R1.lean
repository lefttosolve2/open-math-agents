import OMAReductions.R_opg_exact_colorings_of_graphs_R1

-- Reduction opg-exact-colorings-of-graphs.R1.H3.R1 of step opg-exact-colorings-of-graphs.R1.H3
-- Credit: @para1lel

namespace OMA.R_opg_exact_colorings_of_graphs_R1_H3_R1

open OMA.S_opg_exact_colorings_of_graphs

/-- A rainbow complete bipartite core contributes one color for each pair of selected
vertices on opposite sides. Every other edge has a single background color. -/
lemma rectangleAvoid {c m a b : ℕ} (hc : a * b + 1 = c)
    (havoid : ∀ i ≤ a, ∀ j ≤ b, 1 + i * j ≠ m) : ¬ P c m := by
  classical
  let e : Option (Fin a × Fin b) ≃ Fin c :=
    Fintype.equivOfCardEq (by simpa [Nat.add_comm] using hc)
  let paint (lo hi : ℕ) : Option (Fin a × Fin b) :=
    if hlo : lo < a then
      if hhi : a ≤ hi ∧ hi < a + b then
        some (⟨lo, hlo⟩, ⟨hi - a, by omega⟩)
      else none
    else none
  let col : Sym2 ℕ → Fin c := Sym2.lift
    ⟨fun x y => e (paint (min x y) (max x y)), fun x y => by
      change e (paint (min x y) (max x y)) = e (paint (min y x) (max y x))
      rw [min_comm x y, max_comm x y]⟩
  have col_mk (x y : ℕ) : col s(x,y) = e (paint (min x y) (max x y)) := rfl
  have paint_cross (i : Fin a) (j : Fin b) :
      paint (min i.val (a + j.val)) (max i.val (a + j.val)) = some (i,j) := by
    have hi := i.isLt
    have hj := j.isLt
    have hle : i.val ≤ a + j.val := by omega
    have hab : a ≤ a + j.val ∧ a + j.val < a + b := by omega
    simp only [paint, min_eq_left hle, max_eq_right hle, dif_pos hi, dif_pos hab,
      Nat.add_sub_cancel_left]
  have colorSet (S : Set ℕ) (hS : S.Infinite) :
      colorsOn col S = e '' (insert none (some ''
        (({i : Fin a | i.val ∈ S} : Set (Fin a)) ×ˢ {j : Fin b | a + j.val ∈ S}))) := by
    ext k
    constructor
    · rintro ⟨x,hx,y,hy,_,rfl⟩
      rw [col_mk]
      refine ⟨paint (min x y) (max x y), ?_, rfl⟩
      by_cases hlo : min x y < a
      · by_cases hhi : a ≤ max x y ∧ max x y < a + b
        · have hlomem : min x y ∈ S := by rcases min_choice x y with h | h <;> rwa [h]
          have hhimem : max x y ∈ S := by rcases max_choice x y with h | h <;> rwa [h]
          let i : Fin a := ⟨min x y,hlo⟩
          let j : Fin b := ⟨max x y - a, by omega⟩
          have hj : a + j.val = max x y := by dsimp [j]; omega
          have hjmem : a + j.val ∈ S := by rwa [hj]
          exact Set.mem_insert_of_mem _ ⟨(i,j), ⟨hlomem,hjmem⟩,
            by simp only [paint, dif_pos hlo, dif_pos hhi, i, j]⟩
        · simp only [paint, dif_pos hlo, dif_neg hhi, Set.mem_insert_iff, true_or]
      · simp only [paint, dif_neg hlo, Set.mem_insert_iff, true_or]
    · rintro ⟨v,hv,rfl⟩
      rcases Set.mem_insert_iff.mp hv with rfl | ⟨⟨i,j⟩,⟨hi,hj⟩,rfl⟩
      · obtain ⟨x,hx,y,hy,hxy⟩ := (hS.sdiff (Set.finite_lt_nat (a + b))).nontrivial
        have hxa : a ≤ x := by have := hx.2; change ¬ x < a + b at this; omega
        have hya : a ≤ y := by have := hy.2; change ¬ y < a + b at this; omega
        refine ⟨x,hx.1,y,hy.1,hxy,?_⟩
        rw [col_mk]
        simp only [paint, dif_neg (not_lt_of_ge (le_min hxa hya))]
      · exact ⟨i.val,hi,a + j.val,hj,by have := i.isLt; omega,
          by rw [col_mk,paint_cross]⟩
  have hexact : colorsOn col Set.univ = Set.univ := by
    rw [colorSet Set.univ Set.infinite_univ]
    apply Set.eq_univ_of_forall
    intro k
    refine ⟨e.symm k, ?_, e.apply_symm_apply k⟩
    cases e.symm k with
    | none => exact Set.mem_insert _ _
    | some v => exact Set.mem_insert_of_mem _ ⟨v, ⟨Set.mem_univ _, Set.mem_univ _⟩, rfl⟩
  intro hP
  obtain ⟨S,hS,hcard⟩ := hP col hexact
  let A : Set (Fin a) := {i | i.val ∈ S}
  let B : Set (Fin b) := {j | a + j.val ∈ S}
  have hA : A.ncard ≤ a := by
    simpa using Set.ncard_le_ncard (show A ⊆ Set.univ from Set.subset_univ _)
  have hB : B.ncard ≤ b := by
    simpa using Set.ncard_le_ncard (show B ⊆ Set.univ from Set.subset_univ _)
  rw [colorSet S hS] at hcard
  change (e '' (insert none (some '' (A ×ˢ B)))).ncard = m at hcard
  rw [Set.ncard_image_of_injective _ e.injective,
    Set.ncard_insert_of_notMem (by simp), Set.ncard_image_of_injective _ (Option.some_injective _),
    Set.ncard_prod, Nat.add_comm] at hcard
  exact havoid A.ncard hA B.ncard hB hcard

/-- Each prime supplies a rectangular witness whose number of colors is quadratic in it. -/
lemma primeRectangleAvoid {p : ℕ} (hp : p.Prime) :
    ¬ P ((p - 1) * (p - 1) + 1) (p + 1) := by
  refine rectangleAvoid (a := p - 1) (b := p - 1) rfl ?_
  intro i hi j hj h
  have hp' := hp.pos
  have hprod : i * j = p := by omega
  have hd : i ∣ p := ⟨j, hprod.symm⟩
  rcases (Nat.dvd_prime hp).mp hd with rfl | rfl
  · simp only [one_mul] at hprod
    omega
  · omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/87f687ea577634998a47c2d0b999dd4333232126/reductions/opg-exact-colorings-of-graphs.R2.lean#L135-L158 (via LTS Wiki)
lemma pullbackPalette {V : Type} {c : ℕ} (p : ℕ → V) (a : V) (code : Sym2 V → Fin c)
    (S : Set ℕ) (hS : S.Infinite)
    (hp : ∀ x y, p x = p y → x ≠ y → p x = a)
    (hcore : {x | p x ≠ a}.Finite) :
    colorsOn (code ∘ Sym2.map p) S =
      {code s(a,a)} ∪ {k | ∃ u ∈ p '' S, ∃ v ∈ p '' S, u ≠ v ∧ code s(u,v) = k} := by
  ext k
  simp only [colorsOn, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x,hx,y,hy,hxy,rfl⟩
    change code s(p x,p y) = code s(a,a) ∨ _
    by_cases he : p x = p y
    · left
      rw [← he, hp x y he hxy]
    · exact Or.inr ⟨p x,⟨x,hx,rfl⟩,p y,⟨y,hy,rfl⟩,he,rfl⟩
  · rintro (rfl | ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,hxy,rfl⟩)
    · have hi : (S \ {x | p x ≠ a}).Infinite := hS.sdiff hcore
      have ⟨x,hx,y,hy,hne⟩ := hi.nontrivial
      have hxa : p x = a := by simpa using hx.2
      have hya : p y = a := by simpa using hy.2
      refine ⟨x,hx.1,y,hy.1,hne,?_⟩
      change code s(p x,p y) = _
      rw [hxa,hya]
    · exact ⟨x,hx,y,hy,fun h => hxy (congrArg p h),rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/87f687ea577634998a47c2d0b999dd4333232126/reductions/opg-exact-colorings-of-graphs.R2.lean#L261-L292 (via LTS Wiki)
lemma P_implies_rooted {c m : ℕ} (hP : P c m) (n : ℕ)
    (code : Sym2 (Option (Fin n)) → Fin c)
    (hexact : {code s(none,none)} ∪ {k | ∃ u v, u ≠ v ∧ code s(u,v)=k} = Set.univ) :
    ∃ U : Set (Option (Fin n)), none ∈ U ∧
      ({code s(none,none)} ∪ {k | ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ code s(u,v)=k}).ncard = m := by
  let p (i : ℕ) : Option (Fin n) := if h : i < n then some ⟨i,h⟩ else none
  have hps : Function.Surjective p := by
    intro u
    cases u with
    | none => exact ⟨n, by simp [p]⟩
    | some v => exact ⟨v.val, by simp [p, v.isLt]⟩
  have hpeq (x y : ℕ) (he : p x = p y) (hne : x ≠ y) : p x = none := by
    by_cases hx : x < n
    · by_cases hy : y < n
      · simp [p,hx,hy,Fin.ext_iff] at he
        exact (hne he).elim
      · simp [p,hx,hy] at he
    · simp [p,hx]
  have hpfinite : {x | p x ≠ none}.Finite :=
    (Set.finite_lt_nat n).subset (fun x hx => by
      by_contra hn
      change ¬ x < n at hn
      exact hx (by simp [p, hn]))
  have huniv : p '' (Set.univ : Set ℕ) = Set.univ := Set.image_univ_of_surjective hps
  have hcol : colorsOn (code ∘ Sym2.map p) Set.univ = Set.univ := by
    rw [pullbackPalette p none code _ Set.infinite_univ hpeq hpfinite, huniv, ← hexact]
    simp
  obtain ⟨S, hS, hcolors⟩ := hP _ hcol
  refine ⟨p '' S, ?_, ?_⟩
  · obtain ⟨x,hx⟩ := (hS.sdiff hpfinite).nonempty
    exact ⟨x,hx.1,by simpa using hx.2⟩
  · rwa [pullbackPalette p none code S hS hpeq hpfinite] at hcolors

/-- A finite core with one fixed color on cross edges and one on the infinite tail. -/
lemma uniformTailAvoid {c m n : ℕ} (base cross : Fin c) (core : Sym2 (Fin n) → Fin c)
    (hexact : (let U := (Set.univ : Set (Fin n));
      {base} ∪ ({k | U.Nonempty ∧ k = cross} ∪
        {k | ∃ i ∈ U, ∃ j ∈ U, i ≠ j ∧ core s(i,j) = k})) = Set.univ)
    (havoid : ∀ U : Set (Fin n),
      ({base} ∪ ({k | U.Nonempty ∧ k = cross} ∪
        {k | ∃ i ∈ U, ∃ j ∈ U, i ≠ j ∧ core s(i,j) = k})).ncard ≠ m) : ¬ P c m := by
  let color (x y : Option (Fin n)) : Fin c := match x, y with
    | none, none => base
    | some i, some j => core s(i,j)
    | _, _ => cross
  let code : Sym2 (Option (Fin n)) → Fin c := Sym2.lift ⟨color, fun x y => by
    cases x <;> cases y <;> simp [color, Sym2.eq_swap]⟩
  have palette (U : Set (Option (Fin n))) (hr : none ∈ U) :
      {code s(none,none)} ∪ {k | ∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ code s(u,v) = k} =
      {base} ∪ ({k | (some ⁻¹' U).Nonempty ∧ k = cross} ∪
        {k | ∃ i ∈ some ⁻¹' U, ∃ j ∈ some ⁻¹' U, i ≠ j ∧ core s(i,j) = k}) := by
    ext k
    change (k = base ∨ (∃ u ∈ U, ∃ v ∈ U, u ≠ v ∧ code s(u,v) = k)) ↔ _
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨(_ | i), hi, (_ | j), hj, hne, hcolor⟩
      · exact (hne rfl).elim
      · exact Or.inl ⟨⟨j,hj⟩,hcolor.symm⟩
      · exact Or.inl ⟨⟨i,hi⟩,hcolor.symm⟩
      · exact Or.inr ⟨i,hi,j,hj,fun h => hne (congrArg some h),hcolor⟩
    · rintro (⟨⟨i,hi⟩,rfl⟩ | ⟨i,hi,j,hj,hne,hcolor⟩)
      · exact ⟨none,hr,some i,hi,by simp,rfl⟩
      · exact ⟨some i,hi,some j,hj,fun h => hne (Option.some.inj h),hcolor⟩
  have hcode : {code s(none,none)} ∪ {k | ∃ u v, u ≠ v ∧ code s(u,v)=k} = Set.univ := by
    have huniv := palette Set.univ (Set.mem_univ _)
    simpa using huniv.trans (by simpa using hexact)
  intro hP
  obtain ⟨U,hr,hU⟩ := P_implies_rooted hP n code hcode
  rw [palette U hr] at hU
  exact havoid (some ⁻¹' U) hU

/-- In the sparse palette range, construct the core only where rectangular colorings fail. -/
def H1 : Prop :=
  ∀ c m : ℕ, 3 ≤ m → m < c → m * m < c →
    (∀ a b : ℕ, a * b + 1 = c → ∃ i ≤ a, ∃ j ≤ b, 1 + i * j = m) →
    ∃ n ≤ 2 * c, ∃ (base cross : Fin c) (core : Sym2 (Fin n) → Fin c),
      let palette := fun U : Set (Fin n) =>
        {base} ∪ ({k | U.Nonempty ∧ k = cross} ∪
          {k | ∃ i ∈ U, ∃ j ∈ U, i ≠ j ∧ core s(i,j) = k})
      palette Set.univ = Set.univ ∧ ∀ U, (palette U).ncard ≠ m

/-- Below the quadratic cutoff, construct the core only where rectangular colorings fail. -/
def H2 : Prop :=
  ∀ c m : ℕ, 3 ≤ m → m < c → c ≤ m * m →
    (∀ a b : ℕ, a * b + 1 = c → ∃ i ≤ a, ∃ j ≤ b, 1 + i * j = m) →
    ∃ n ≤ 2 * c, ∃ (base cross : Fin c) (core : Sym2 (Fin n) → Fin c),
      let palette := fun U : Set (Fin n) =>
        {base} ∪ ({k | U.Nonempty ∧ k = cross} ∪
          {k | ∃ i ∈ U, ∃ j ∈ U, i ≠ j ∧ core s(i,j) = k})
      palette Set.univ = Set.univ ∧ ∀ U, (palette U).ncard ≠ m

theorem main : H1 → H2 → OMA.R_opg_exact_colorings_of_graphs_R1.H3 := by
  intro h1 h2 c m hm hmc
  by_cases hf : ∃ a b : ℕ, a * b + 1 = c ∧ ∀ i ≤ a, ∀ j ≤ b, 1 + i * j ≠ m
  · obtain ⟨a,b,hc,ha⟩ := hf
    exact rectangleAvoid hc ha
  · push Not at hf
    by_cases h : m * m < c
    · obtain ⟨n,_,base,cross,code,he,ha⟩ := h1 c m hm hmc h hf
      exact uniformTailAvoid base cross code he ha
    · obtain ⟨n,_,base,cross,code,he,ha⟩ := h2 c m hm hmc (by omega) hf
      exact uniformTailAvoid base cross code he ha

end OMA.R_opg_exact_colorings_of_graphs_R1_H3_R1
