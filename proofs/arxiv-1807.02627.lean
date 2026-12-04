import OMAStatements.S_arxiv_1807_02627

open OMA.S_arxiv_1807_02627

private lemma strict_formula {A : Type*} [AddCommGroup A] (G : Globular A) (c : Composition G)
    (hc : Strict G c) (i : ℕ) (p : {p : A × A // Matching G i p.1 p.2}) :
    c i p = p.1.1 + p.1.2 - G.boundary true i p.1.1 := by
  rcases p with ⟨⟨x, y⟩, hxy⟩
  have h1 : Composes G c i x (G.boundary true i x) x := hc.rightUnit i x
  have hb0 : G.boundary false i (y - G.boundary true i x) = 0 := by
    rw [map_sub, hxy, G.above false false le_rfl, sub_self]
  have h2 : Composes G c i 0 (y - G.boundary true i x) (y - G.boundary true i x) := by
    simpa only [hb0] using hc.leftUnit i (y - G.boundary true i x)
  have hadd := hc.add i x (G.boundary true i x) x 0 (y - G.boundary true i x)
    (y - G.boundary true i x) h1 h2
  have hadd' : Composes G c i x y (x + y - G.boundary true i x) := by
    convert hadd using 1 <;> abel
  rcases hadd' with ⟨_, heq⟩
  exact heq

private def canonComp {A : Type*} [AddCommGroup A] (G : Globular A) : Composition G :=
  fun i p => p.1.1 + p.1.2 - G.boundary true i p.1.1

private lemma canonComp_strict {A : Type*} [AddCommGroup A] (G : Globular A) :
    Strict G (canonComp G) where
  leftUnit := fun i x =>
    ⟨by change G.boundary true i (G.boundary false i x) = G.boundary false i x
        exact G.above true false le_rfl x,
     by change G.boundary false i x + x - G.boundary true i (G.boundary false i x) = x
        rw [G.above true false le_rfl x]; abel⟩
  rightUnit := fun i x =>
    ⟨by change G.boundary true i x = G.boundary false i (G.boundary true i x)
        exact (G.above false true le_rfl x).symm,
     by change x + G.boundary true i x - G.boundary true i x = x; abel⟩
  source := fun i x y z ⟨hxy, hz⟩ => by
    subst hz
    change G.boundary false i (x + y - G.boundary true i x) = G.boundary false i x
    rw [map_sub, map_add, G.above false true le_rfl x, ← hxy]
    abel
  target := fun i x y z ⟨hxy, hz⟩ => by
    subst hz
    change G.boundary true i (x + y - G.boundary true i x) = G.boundary true i y
    rw [map_sub, map_add, G.above true true le_rfl x]
    abel
  higher := fun ε i j x y z hij ⟨hxy, hz⟩ => by
    subst hz
    refine ⟨?_, ?_⟩
    · change G.boundary true i (G.boundary ε j x) = G.boundary false i (G.boundary ε j y)
      rw [G.below true ε hij x, G.below false ε hij y, hxy]
    · change G.boundary ε j x + G.boundary ε j y - G.boundary true i (G.boundary ε j x) =
        G.boundary ε j (x + y - G.boundary true i x)
      rw [map_sub, map_add, G.below true ε hij x, G.above ε true (le_of_lt hij) x]
  assoc := fun i x y z u v ⟨hyz, hu⟩ ⟨hxu, hv⟩ => by
    subst hu; subst hv
    dsimp only [canonComp] at hxu ⊢
    have hxy : Matching G i x y := by
      change G.boundary true i x = G.boundary false i y
      rw [hxu, map_sub, map_add, G.above false true le_rfl y, ← hyz]
      abel
    refine ⟨x + y - G.boundary true i x, ⟨hxy, rfl⟩, ?_, ?_⟩
    · change G.boundary true i (x + y - G.boundary true i x) = G.boundary false i z
      rw [map_sub, map_add, G.above true true le_rfl x, hyz]
      abel
    · change (x + y - G.boundary true i x) + z - G.boundary true i (x + y - G.boundary true i x) =
        x + (y + z - G.boundary true i y) - G.boundary true i x
      rw [map_sub, map_add, G.above true true le_rfl x]
      abel
  interchange := fun i j x y z w a b d hij ⟨hxy, ha⟩ ⟨hzw, hb⟩ ⟨hab, hd⟩ => by
    subst ha; subst hb; subst hd
    dsimp only [canonComp] at hab ⊢
    have h1 : G.boundary true i (x + y - G.boundary true j x) = G.boundary true i x := by
      rw [map_sub, map_add, G.below true true hij x]
      have hbi : G.boundary true i y = G.boundary true i x := by
        calc G.boundary true i y = G.boundary true i (G.boundary false j y) := (G.below true false hij y).symm
          _ = G.boundary true i (G.boundary true j x) := by rw [← hxy]
          _ = G.boundary true i x := G.below true true hij x
      rw [hbi]; abel
    have h2 : G.boundary false i (z + w - G.boundary true j z) = G.boundary false i z := by
      rw [map_sub, map_add, G.below false true hij z]
      have hbi : G.boundary false i w = G.boundary false i z := by
        calc G.boundary false i w = G.boundary false i (G.boundary false j w) := (G.below false false hij w).symm
          _ = G.boundary false i (G.boundary true j z) := by rw [← hzw]
          _ = G.boundary false i z := G.below false true hij z
      rw [hbi]; abel
    have hxz : Matching G i x z := by
      change G.boundary true i x = G.boundary false i z
      rw [← h1, ← h2]; exact hab
    have hyw : Matching G i y w := by
      change G.boundary true i y = G.boundary false i w
      calc G.boundary true i y = G.boundary true i (G.boundary false j y) := (G.below true false hij y).symm
        _ = G.boundary true i (G.boundary true j x) := by rw [← hxy]
        _ = G.boundary true i x := G.below true true hij x
        _ = G.boundary false i z := hxz
        _ = G.boundary false i (G.boundary true j z) := (G.below false true hij z).symm
        _ = G.boundary false i (G.boundary false j w) := by rw [hzw]
        _ = G.boundary false i w := G.below false false hij w
    refine ⟨x + z - G.boundary true i x, y + w - G.boundary true i y, ⟨hxz, rfl⟩, ⟨hyw, rfl⟩, ?_, ?_⟩
    · change G.boundary true j (x + z - G.boundary true i x) =
        G.boundary false j (y + w - G.boundary true i y)
      rw [map_sub, map_add, map_sub, map_add, G.above true true (le_of_lt hij) x,
        G.above false true (le_of_lt hij) y, hxy, hzw]
      have hbi : G.boundary true i y = G.boundary true i x := by
        calc G.boundary true i y = G.boundary true i (G.boundary false j y) := (G.below true false hij y).symm
          _ = G.boundary true i (G.boundary true j x) := by rw [← hxy]
          _ = G.boundary true i x := G.below true true hij x
      rw [hbi]
    · change (x + z - G.boundary true i x) + (y + w - G.boundary true i y) -
          G.boundary true j (x + z - G.boundary true i x) =
        (x + y - G.boundary true j x) + (z + w - G.boundary true j z) -
          G.boundary true i (x + y - G.boundary true j x)
      rw [map_sub, map_add, G.above true true (le_of_lt hij) x, h1]
      have hbi : G.boundary true i y = G.boundary true i x := by
        calc G.boundary true i y = G.boundary true i (G.boundary false j y) := (G.below true false hij y).symm
          _ = G.boundary true i (G.boundary true j x) := by rw [← hxy]
          _ = G.boundary true i x := G.below true true hij x
      rw [hbi]
      abel
  add := fun i x y z x' y' z' ⟨hxy, hz⟩ ⟨hxy', hz'⟩ => by
    subst hz; subst hz'
    refine ⟨?_, ?_⟩
    · change G.boundary true i (x + x') = G.boundary false i (y + y')
      rw [map_add, map_add, hxy, hxy']
    · change (x + x') + (y + y') - G.boundary true i (x + x') =
        (x + y - G.boundary true i x) + (x' + y' - G.boundary true i x')
      rw [map_add]
      abel

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_02627.main := by
  intro A B _ _ G H
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨canonComp G, canonComp_strict G, fun c hc => ?_⟩
    funext i p
    exact strict_formula G c hc i p
  · intro c hc i p
    exact strict_formula G c hc i p
  · intro c d hc hd f hf i x y z ⟨hxy, hz⟩
    subst hz
    have hmatch : Matching H i (f x) (f y) := by
      change H.boundary true i (f x) = H.boundary false i (f y)
      rw [← hf, ← hf, hxy]
    refine ⟨hmatch, ?_⟩
    rw [strict_formula H d hd i ⟨(f x, f y), hmatch⟩,
      strict_formula G c hc i ⟨(x, y), hxy⟩]
    dsimp only
    rw [map_sub, map_add, hf]
