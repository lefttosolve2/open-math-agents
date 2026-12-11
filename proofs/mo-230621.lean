import OMAStatements.S_mo_230621

namespace OMA.S_mo_230621

/-! ### 1. Well-definedness of Euler integration -/

private def restrictComb (X : ConstructibleSpace) (R : X.CSet)
    (L : List (Int × X.CSet)) : List (Int × X.CSet) :=
  L.map (fun (a, W) => (a, X.inter W R))

private theorem evalComb_restrict (X : ConstructibleSpace) (R : X.CSet)
    (L : List (Int × X.CSet)) (x : X.Pt) :
    evalComb X (restrictComb X R L) x = if X.mem R x then evalComb X L x else 0 := by
  induction L with
  | nil =>
    dsimp [restrictComb, List.map, evalComb]
    cases X.mem R x <;> rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, W⟩
    dsimp [restrictComb, List.map, evalComb] at ih ⊢
    rw [ih, X.mem_inter]
    cases X.mem R x <;> cases X.mem W x <;> simp

private theorem evalComb_append (X : ConstructibleSpace)
    (L₁ L₂ : List (Int × X.CSet)) (x : X.Pt) :
    evalComb X (L₁ ++ L₂) x = evalComb X L₁ x + evalComb X L₂ x := by
  induction L₁ with
  | nil => simp [evalComb]
  | cons hd tl ih =>
    rcases hd with ⟨a, W⟩
    dsimp [evalComb]
    rw [ih, Int.add_assoc]

private theorem eulerIntegral_append (X : ConstructibleSpace)
    (L₁ L₂ : List (Int × X.CSet)) :
    eulerIntegral X (L₁ ++ L₂) = eulerIntegral X L₁ + eulerIntegral X L₂ := by
  induction L₁ with
  | nil => simp [eulerIntegral]
  | cons hd tl ih =>
    rcases hd with ⟨a, W⟩
    dsimp [eulerIntegral]
    rw [ih, Int.add_assoc]

private theorem evalComb_scale (X : ConstructibleSpace) (k : Int)
    (L : List (Int × X.CSet)) (x : X.Pt) :
    evalComb X (L.map (fun (a, W) => (k * a, W))) x = k * evalComb X L x := by
  induction L with
  | nil => simp [evalComb]
  | cons hd tl ih =>
    rcases hd with ⟨a, W⟩
    dsimp [List.map, evalComb] at ih ⊢
    rw [ih, Int.mul_add]
    cases X.mem W x <;> simp

private theorem eulerIntegral_scale (X : ConstructibleSpace) (k : Int)
    (L : List (Int × X.CSet)) :
    eulerIntegral X (L.map (fun (a, W) => (k * a, W))) = k * eulerIntegral X L := by
  induction L with
  | nil => simp [eulerIntegral]
  | cons hd tl ih =>
    rcases hd with ⟨a, W⟩
    dsimp [List.map, eulerIntegral] at ih ⊢
    rw [ih, Int.mul_add, Int.mul_assoc]

private theorem chi_split4 (X : ConstructibleSpace) (U W V : X.CSet) :
    X.chi U =
      X.chi (X.inter U (X.inter W V)) +
      X.chi (X.inter U (X.diff W V)) +
      X.chi (X.inter U (X.diff V W)) +
      X.chi (X.inter U (X.diff (X.diff X.univ W) V)) := by
  have h1 := X.chi_split U W
  have h2 := X.chi_split (X.inter U W) V
  have h3 := X.chi_split (X.diff U W) V
  have e1 : X.chi (X.inter (X.inter U W) V) = X.chi (X.inter U (X.inter W V)) :=
    X.chi_ext _ _ (fun x => by
      simp only [X.mem_inter]
      cases X.mem U x <;> cases X.mem W x <;> cases X.mem V x <;> rfl)
  have e2 : X.chi (X.diff (X.inter U W) V) = X.chi (X.inter U (X.diff W V)) :=
    X.chi_ext _ _ (fun x => by
      simp only [X.mem_inter, X.mem_diff]
      cases X.mem U x <;> cases X.mem W x <;> cases X.mem V x <;> rfl)
  have e3 : X.chi (X.inter (X.diff U W) V) = X.chi (X.inter U (X.diff V W)) :=
    X.chi_ext _ _ (fun x => by
      simp only [X.mem_inter, X.mem_diff]
      cases X.mem U x <;> cases X.mem W x <;> cases X.mem V x <;> rfl)
  have e4 : X.chi (X.diff (X.diff U W) V) = X.chi (X.inter U (X.diff (X.diff X.univ W) V)) :=
    X.chi_ext _ _ (fun x => by
      simp only [X.mem_inter, X.mem_diff, X.mem_univ]
      cases X.mem U x <;> cases X.mem W x <;> cases X.mem V x <;> rfl)
  omega

private theorem eulerIntegral_split4 (X : ConstructibleSpace) (L : List (Int × X.CSet))
    (W V : X.CSet) :
    eulerIntegral X L =
      eulerIntegral X (restrictComb X (X.inter W V) L) +
      eulerIntegral X (restrictComb X (X.diff W V) L) +
      eulerIntegral X (restrictComb X (X.diff V W) L) +
      eulerIntegral X (restrictComb X (X.diff (X.diff X.univ W) V) L) := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c, U⟩
    dsimp [restrictComb, List.map, eulerIntegral] at ih ⊢
    have hU := chi_split4 X U W V
    rw [ih, hU, Int.mul_add, Int.mul_add, Int.mul_add]
    omega

private theorem eulerIntegral_zero_aux (X : ConstructibleSpace) :
    ∀ (L : List (Int × X.CSet)) (a : Int) (W : X.CSet),
      (∀ x, (if X.mem W x then a else 0) + evalComb X L x = 0) →
      a * X.chi W + eulerIntegral X L = 0
  | [], a, W, h => by
    dsimp [evalComb, eulerIntegral] at h ⊢
    by_cases ha : a = 0
    · rw [ha]; simp
    · have hW : ∀ x, X.mem W x = false := by
        intro x
        have hx := h x
        cases hmx : X.mem W x with
        | false => rfl
        | true =>
          rw [hmx] at hx
          simp at hx
          exact absurd hx ha
      rw [X.chi_empty_of_forall_false W hW]
      simp
  | (b, V) :: rest, a, W, h => by
    let R1 := X.inter W V
    let R2 := X.diff W V
    let R3 := X.diff V W
    let R4 := X.diff (X.diff X.univ W) V
    have h1 : (a + b) * X.chi R1 + eulerIntegral X (restrictComb X R1 rest) = 0 := by
      refine eulerIntegral_zero_aux X (restrictComb X R1 rest) (a + b) R1 (fun x => ?_)
      rw [evalComb_restrict]
      have hx := h x
      dsimp [evalComb] at hx
      dsimp [R1]
      rw [X.mem_inter]
      (cases hW : X.mem W x <;> cases hV : X.mem V x <;> simp_all); omega
    have h2 : a * X.chi R2 + eulerIntegral X (restrictComb X R2 rest) = 0 := by
      refine eulerIntegral_zero_aux X (restrictComb X R2 rest) a R2 (fun x => ?_)
      rw [evalComb_restrict]
      have hx := h x
      dsimp [evalComb] at hx
      dsimp [R2]
      rw [X.mem_diff]
      cases hW : X.mem W x <;> cases hV : X.mem V x <;> simp_all
    have h3 : b * X.chi R3 + eulerIntegral X (restrictComb X R3 rest) = 0 := by
      refine eulerIntegral_zero_aux X (restrictComb X R3 rest) b R3 (fun x => ?_)
      rw [evalComb_restrict]
      have hx := h x
      dsimp [evalComb] at hx
      dsimp [R3]
      rw [X.mem_diff]
      cases hW : X.mem W x <;> cases hV : X.mem V x <;> simp_all
    have h4 : 0 * X.chi R4 + eulerIntegral X (restrictComb X R4 rest) = 0 := by
      refine eulerIntegral_zero_aux X (restrictComb X R4 rest) 0 R4 (fun x => ?_)
      rw [evalComb_restrict]
      have hx := h x
      dsimp [evalComb] at hx
      dsimp [R4]
      rw [X.mem_diff, X.mem_diff, X.mem_univ]
      cases hW : X.mem W x <;> cases hV : X.mem V x <;> simp_all
    have hW : X.chi W = X.chi R1 + X.chi R2 := X.chi_split W V
    have hV : X.chi V = X.chi R1 + X.chi R3 := by
      have hs := X.chi_split V W
      have he : X.chi (X.inter V W) = X.chi R1 :=
        X.chi_ext _ _ (fun x => by
          dsimp [R1]; simp only [X.mem_inter]
          cases X.mem V x <;> cases X.mem W x <;> rfl)
      rw [hs, he]
    have hrest := eulerIntegral_split4 X rest W V
    dsimp [eulerIntegral]
    dsimp [R1, R2, R3, R4] at h1 h2 h3 h4 hW hV
    rw [hW, hV, hrest, Int.mul_add, Int.mul_add, Int.add_mul] at *
    omega
termination_by L _ _ _ => L.length
decreasing_by all_goals simp [restrictComb]

private theorem eulerIntegral_well_defined (X : ConstructibleSpace)
    (L₁ L₂ : List (Int × X.CSet))
    (h : ∀ x, evalComb X L₁ x = evalComb X L₂ x) :
    eulerIntegral X L₁ = eulerIntegral X L₂ := by
  let Lneg := L₂.map (fun (a, W) => ((-1 : Int) * a, W))
  have hzero := eulerIntegral_zero_aux X (L₁ ++ Lneg) 0 X.empty (fun x => by
    rw [X.mem_empty, evalComb_append, evalComb_scale, h x]
    omega)
  rw [eulerIntegral_append, eulerIntegral_scale] at hzero
  omega

/-! ### 2. Pushforward well-definedness, additivity, and indicator property -/

private theorem pushforward_basic (X Y : ConstructibleSpace) (f : Morphism X Y) :
    (∀ L₁ L₂, (∀ x, evalComb X L₁ x = evalComb X L₂ x) →
      ∀ p, pushforwardComb f L₁ p = pushforwardComb f L₂ p) ∧
    (∀ L₁ L₂ p, pushforwardComb f (L₁ ++ L₂) p =
      pushforwardComb f L₁ p + pushforwardComb f L₂ p) ∧
    (∀ W p, pushforwardComb f [(1, W)] p = X.chi (X.inter W (f.fiber p))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L₁ L₂ heq p
    refine eulerIntegral_well_defined X _ _ (fun x => ?_)
    change evalComb X (restrictComb X (f.fiber p) L₁) x =
      evalComb X (restrictComb X (f.fiber p) L₂) x
    rw [evalComb_restrict, evalComb_restrict, heq x]
  · intro L₁ L₂ p
    dsimp [pushforwardComb]
    rw [List.map_append, eulerIntegral_append]
  · intro W p
    dsimp [pushforwardComb, List.map, eulerIntegral]
    omega

/-! ### 3. Constructibility via stratification -/

private theorem evalComb_strat_aux (Y : ConstructibleSpace) (c : Y.CSet → Int) (p : Y.Pt) :
    ∀ (l : List Y.CSet),
      (∀ i j (hi : i < l.length) (hj : j < l.length),
        i ≠ j → Y.mem (l[i]'hi) p = true → Y.mem (l[j]'hj) p = false) →
      (∀ (i : Nat) (hi : i < l.length), Y.mem (l[i]'hi) p = true →
        evalComb Y (l.map (fun S => (c S, S))) p = c (l[i]'hi)) ∧
      ((∀ S ∈ l, Y.mem S p = false) →
        evalComb Y (l.map (fun S => (c S, S))) p = 0)
  | [], _ =>
    ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ => rfl⟩
  | S :: rest, hdisj => by
    have hdisj_rest : ∀ i j (hi : i < rest.length) (hj : j < rest.length),
        i ≠ j → Y.mem (rest[i]'hi) p = true → Y.mem (rest[j]'hj) p = false := by
      intro i j hi hj hne hmem
      exact hdisj (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj)
        (fun h => hne (Nat.succ.inj h)) hmem
    have ih := evalComb_strat_aux Y c p rest hdisj_rest
    refine ⟨?_, ?_⟩
    · intro i hi hmem
      cases i with
      | zero =>
        dsimp [List.map, evalComb] at hmem ⊢
        rw [hmem]
        have hrest_false : ∀ T ∈ rest, Y.mem T p = false := by
          intro T hT
          rcases List.mem_iff_getElem.mp hT with ⟨j, hj, rfl⟩
          exact hdisj 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj)
            (Nat.zero_ne_add_one j) hmem
        rw [ih.2 hrest_false]
        simp
      | succ i' =>
        have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
        have hS_false : Y.mem S p = false :=
          hdisj (i' + 1) 0 hi (Nat.zero_lt_succ _) (Nat.succ_ne_zero i') hmem
        dsimp [List.map, evalComb]
        rw [hS_false, ih.1 i' hi' hmem]
        simp
    · intro hall
      dsimp [List.map, evalComb]
      rw [hall S List.mem_cons_self, ih.2 (fun T hT => hall T (List.mem_cons_of_mem S hT))]
      simp

private theorem pushforward_indicator_constructible (X Y : ConstructibleSpace)
    (f : Morphism X Y) (W : X.CSet) (st : Stratification Y Y.univ) (c : Y.CSet → Int)
    (hc : ∀ S ∈ st.strata, ∀ p, Y.mem S p = true → X.chi (X.inter W (f.fiber p)) = c S) :
    IsConstructible Y (pushforwardComb f [(1, W)]) := by
  refine ⟨st.strata.map (fun S => (c S, S)), fun p => ?_⟩
  rcases st.cover p (Y.mem_univ p) with ⟨S, hSm, hSp⟩
  rcases List.mem_iff_getElem.mp hSm with ⟨i, hi, rfl⟩
  have hev := (evalComb_strat_aux Y c p st.strata (fun a b ha hb hne =>
    st.disjoint a b ha hb hne p)).1 i hi hSp
  rw [hev, ← hc _ hSm p hSp]
  dsimp [pushforwardComb, List.map, eulerIntegral]
  omega

private theorem pushforward_all_constructible (X Y : ConstructibleSpace) (f : Morphism X Y)
    (hInd : ∀ W, IsConstructible Y (pushforwardComb f [(1, W)])) :
    ∀ L, IsConstructible Y (pushforwardComb f L)
  | [] => ⟨[], fun _ => rfl⟩
  | (a, W) :: rest => by
    rcases hInd W with ⟨LW, hLW⟩
    rcases pushforward_all_constructible X Y f hInd rest with ⟨Lrest, hLrest⟩
    refine ⟨LW.map (fun (b, U) => (a * b, U)) ++ Lrest, fun p => ?_⟩
    rw [evalComb_append, evalComb_scale, hLW p, hLrest p]
    dsimp [pushforwardComb, List.map, eulerIntegral]
    rw [Int.one_mul, Int.add_zero]

/-! ### 4. Uniqueness of pushforward -/

private theorem pushforward_unique (X Y : ConstructibleSpace) (f : Morphism X Y)
    (Φ : List (Int × X.CSet) → Y.Pt → Int)
    (h0 : ∀ p, Φ [] p = 0)
    (hcons : ∀ a W rest p, Φ ((a, W) :: rest) p = a * Φ [(1, W)] p + Φ rest p)
    (hind : ∀ W p, Φ [(1, W)] p = X.chi (X.inter W (f.fiber p))) :
    ∀ L p, Φ L p = pushforwardComb f L p
  | [], p => h0 p
  | (a, W) :: rest, p => by
    rw [hcons, hind, pushforward_unique X Y f Φ h0 hcons hind rest p]
    rfl

/-! ### 5. Functoriality (identity and composition) -/

private theorem pushforward_id (X : ConstructibleSpace) (idM : Morphism X X)
    (hid : ∀ x, idM.toFun x = x)
    (hchi : ∀ x, X.chi (idM.fiber x) = 1) :
    ∀ L x, pushforwardComb idM L x = evalComb X L x
  | [], _ => rfl
  | (a, W) :: rest, x => by
    dsimp [pushforwardComb, List.map, eulerIntegral, evalComb]
    rw [← pushforward_id X idM hid hchi rest x]
    dsimp [pushforwardComb]
    cases hWx : X.mem W x with
    | true =>
      have heq : X.chi (X.inter W (idM.fiber x)) = X.chi (idM.fiber x) := by
        refine X.chi_ext _ _ (fun y => ?_)
        rw [X.mem_inter]
        cases hfy : X.mem (idM.fiber x) y with
        | false => simp
        | true =>
          have hyx : y = x := by
            have := (idM.mem_fiber x y).mp hfy
            rw [hid y] at this
            exact this
          subst hyx
          simp [hWx]
      rw [heq, hchi x]
      simp
    | false =>
      have hemp : X.chi (X.inter W (idM.fiber x)) = 0 := by
        refine X.chi_empty_of_forall_false _ (fun y => ?_)
        rw [X.mem_inter]
        cases hfy : X.mem (idM.fiber x) y with
        | false => simp
        | true =>
          have hyx : y = x := by
            have := (idM.mem_fiber x y).mp hfy
            rw [hid y] at this
            exact this
          subst hyx
          simp [hWx]
      rw [hemp]
      simp

private theorem pushforward_comp_exists_comb (X Y Z : ConstructibleSpace)
    (f : Morphism X Y) (g : Morphism Y Z) (h : Morphism X Z) (z : Z.Pt)
    (hstrat : ∀ W : X.CSet,
      ∃ (st : Stratification Y (g.fiber z)) (c : Y.CSet → Int),
        (∀ S ∈ st.strata, ∀ y, Y.mem S y = true → X.chi (X.inter W (f.fiber y)) = c S) ∧
        X.chi (X.inter W (h.fiber z)) =
          eulerIntegral Y (st.strata.map (fun S => (c S, S)))) :
    ∀ L : List (Int × X.CSet),
      ∃ Lg : List (Int × Y.CSet),
        (∀ y, evalComb Y Lg y = if Y.mem (g.fiber z) y then pushforwardComb f L y else 0) ∧
        eulerIntegral Y Lg = pushforwardComb h L z
  | [] => ⟨[], fun y => by cases Y.mem (g.fiber z) y <;> rfl, rfl⟩
  | (a, W) :: rest => by
    rcases hstrat W with ⟨st, c, hc_const, hc_euler⟩
    rcases pushforward_comp_exists_comb X Y Z f g h z hstrat rest with ⟨Lrest, hLrest_ev, hLrest_eu⟩
    let LW : List (Int × Y.CSet) := st.strata.map (fun S => (a * c S, S))
    refine ⟨LW ++ Lrest, ?_, ?_⟩
    · intro y
      rw [evalComb_append, hLrest_ev y]
      have hLW : evalComb Y LW y =
          if Y.mem (g.fiber z) y then a * X.chi (X.inter W (f.fiber y)) else 0 := by
        have hmap : LW = (st.strata.map (fun S => (c S, S))).map (fun (k, S) => (a * k, S)) := by
          dsimp [LW]
          rw [List.map_map]
          rfl
        rw [hmap, evalComb_scale]
        cases hgy : Y.mem (g.fiber z) y with
        | true =>
          rcases st.cover y hgy with ⟨S, hSm, hSy⟩
          rcases List.mem_iff_getElem.mp hSm with ⟨i, hi, rfl⟩
          have hev := (evalComb_strat_aux Y c y st.strata (fun u v hu hv hne =>
            st.disjoint u v hu hv hne y)).1 i hi hSy
          rw [hev, ← hc_const _ hSm y hSy]
          rfl
        | false =>
          have hall : ∀ S ∈ st.strata, Y.mem S y = false := by
            intro S hS
            cases hSy : Y.mem S y with
            | false => rfl
            | true =>
              have htrue := st.subset S hS y hSy
              rw [hgy] at htrue
              cases htrue
          have hev := (evalComb_strat_aux Y c y st.strata (fun u v hu hv hne =>
            st.disjoint u v hu hv hne y)).2 hall
          rw [hev]
          simp
      rw [hLW]
      dsimp [pushforwardComb, List.map, eulerIntegral]
      cases Y.mem (g.fiber z) y <;> simp
    · rw [eulerIntegral_append, hLrest_eu]
      have hmap : LW = (st.strata.map (fun S => (c S, S))).map (fun (k, S) => (a * k, S)) := by
        dsimp [LW]
        rw [List.map_map]
        rfl
      rw [hmap, eulerIntegral_scale, ← hc_euler]
      rfl

private theorem pushforward_comp (X Y Z : ConstructibleSpace)
    (f : Morphism X Y) (g : Morphism Y Z) (h : Morphism X Z)
    (L : List (Int × X.CSet)) (z : Z.Pt) (Lf : List (Int × Y.CSet))
    (hLf : ∀ y, evalComb Y Lf y = pushforwardComb f L y)
    (hstrat : ∀ W : X.CSet,
      ∃ (st : Stratification Y (g.fiber z)) (c : Y.CSet → Int),
        (∀ S ∈ st.strata, ∀ y, Y.mem S y = true → X.chi (X.inter W (f.fiber y)) = c S) ∧
        X.chi (X.inter W (h.fiber z)) =
          eulerIntegral Y (st.strata.map (fun S => (c S, S)))) :
    pushforwardComb h L z = pushforwardComb g Lf z := by
  rcases pushforward_comp_exists_comb X Y Z f g h z hstrat L with ⟨Lg, hLg_ev, hLg_eu⟩
  rw [← hLg_eu]
  refine eulerIntegral_well_defined Y Lg (restrictComb Y (g.fiber z) Lf) (fun y => ?_)
  rw [hLg_ev y, evalComb_restrict, hLf y]

end OMA.S_mo_230621

/-! ### 6. Main theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_230621.main :=
  ⟨OMA.S_mo_230621.eulerIntegral_well_defined,
   OMA.S_mo_230621.pushforward_basic,
   OMA.S_mo_230621.pushforward_indicator_constructible,
   OMA.S_mo_230621.pushforward_all_constructible,
   OMA.S_mo_230621.pushforward_unique,
   OMA.S_mo_230621.pushforward_id,
   OMA.S_mo_230621.pushforward_comp⟩
