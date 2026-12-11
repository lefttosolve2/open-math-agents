import OMAStatements.S_mo_230621
import Mathlib

-- Problem: mo-230621
-- Upstream: https://mathoverflow.net/questions/230621
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_230621

open OMA.S_mo_230621

def restrictInt (X : ConstructibleSpace) (A : X.CSet) :
    List (Int × X.CSet) → Int
  | [] => 0
  | (a, W) :: L => a * X.chi (X.inter W A) + restrictInt X A L

theorem restrict_eq (X : ConstructibleSpace) (A : X.CSet) (L : List (Int × X.CSet)) :
    restrictInt X A L = eulerIntegral X (L.map (fun (a, W) => (a, X.inter W A))) := by
  induction L with
  | nil => rfl
  | cons w L ih =>
    rcases w with ⟨a, W⟩
    simp [restrictInt, eulerIntegral, ih]

theorem restrict_univ (X : ConstructibleSpace) (L : List (Int × X.CSet)) :
    restrictInt X X.univ L = eulerIntegral X L := by
  induction L with
  | nil => rfl
  | cons w L ih =>
    rcases w with ⟨a, W⟩
    have h : X.chi (X.inter W X.univ) = X.chi W :=
      X.chi_ext _ _ (fun x => by simp [X.mem_inter, X.mem_univ])
    simp [restrictInt, eulerIntegral, ih, h]

theorem restrict_split (X : ConstructibleSpace) (A B : X.CSet)
    (L : List (Int × X.CSet)) :
    restrictInt X A L = restrictInt X (X.inter A B) L + restrictInt X (X.diff A B) L := by
  induction L with
  | nil => simp [restrictInt]
  | cons w L ih =>
    rcases w with ⟨a, W⟩
    have h₁ : X.chi (X.inter (X.inter W A) B) = X.chi (X.inter W (X.inter A B)) :=
      X.chi_ext _ _ (fun x => by simp [X.mem_inter, Bool.and_assoc])
    have h₂ : X.chi (X.diff (X.inter W A) B) = X.chi (X.inter W (X.diff A B)) :=
      X.chi_ext _ _ (fun x => by simp [X.mem_inter, X.mem_diff, Bool.and_assoc])
    have h := X.chi_split (X.inter W A) B
    rw [h₁, h₂] at h
    simp only [restrictInt, ih, h]
    ring

theorem restrict_const (X : ConstructibleSpace) (L : List (Int × X.CSet)) :
    ∀ (A : X.CSet) (c : Int),
      (∀ x, X.mem A x = true → evalComb X L x = c) →
      restrictInt X A L = c * X.chi A := by
  induction L with
  | nil =>
    intro A c hc
    by_cases h : ∃ x, X.mem A x = true
    · obtain ⟨x, hx⟩ := h
      have hzero := hc x hx
      simp [evalComb] at hzero
      simp [restrictInt, ← hzero]
    · have hz : X.chi A = 0 := X.chi_empty_of_forall_false A (fun x => by
        cases hmem : X.mem A x
        · rfl
        · exact False.elim (h ⟨x, hmem⟩))
      simp [restrictInt, hz]
  | cons w L ih =>
    rcases w with ⟨a, W⟩
    intro A c hc
    have h₁ : restrictInt X (X.inter A W) L = (c - a) * X.chi (X.inter A W) := by
      apply ih
      intro x hx
      have hx' : X.mem A x = true ∧ X.mem W x = true := by
        simpa [X.mem_inter] using hx
      have hh := hc x hx'.1
      simp [evalComb, hx'.2] at hh
      omega
    have h₂ : restrictInt X (X.diff A W) L = c * X.chi (X.diff A W) := by
      apply ih
      intro x hx
      have hx' : X.mem A x = true ∧ X.mem W x = false := by
        simpa [X.mem_diff] using hx
      simpa [evalComb, hx'.2] using hc x hx'.1
    have hcomm : X.chi (X.inter W A) = X.chi (X.inter A W) :=
      X.chi_ext _ _ (fun x => by simp [X.mem_inter, Bool.and_comm])
    rw [restrictInt, restrict_split X A W L, h₁, h₂, hcomm, X.chi_split A W]
    ring

def scale (X : ConstructibleSpace) (a : Int) (L : List (Int × X.CSet)) :
    List (Int × X.CSet) := L.map (fun (b, W) => (a * b, W))

theorem eval_append (X : ConstructibleSpace) (L M : List (Int × X.CSet)) (x : X.Pt) :
    evalComb X (L ++ M) x = evalComb X L x + evalComb X M x := by
  induction L with
  | nil => simp [evalComb]
  | cons w L ih =>
    rcases w with ⟨a, W⟩
    simp [evalComb, ih, add_assoc]

theorem eval_scale (X : ConstructibleSpace) (a : Int) (L : List (Int × X.CSet)) (x : X.Pt) :
    evalComb X (scale X a L) x = a * evalComb X L x := by
  induction L with
  | nil => simp [scale, evalComb]
  | cons w L ih =>
    rcases w with ⟨b, W⟩
    by_cases hh : X.mem W x = true <;> simp [scale, evalComb, show evalComb X (List.map (fun (b, W) => (a * b, W)) L) x = a * evalComb X L x from ih, hh, mul_add]

theorem restrict_append (X : ConstructibleSpace) (A : X.CSet) (L M : List (Int × X.CSet)) :
    restrictInt X A (L ++ M) = restrictInt X A L + restrictInt X A M := by
  induction L with
  | nil => simp [restrictInt]
  | cons w L ih =>
    rcases w with ⟨a, W⟩
    simp [restrictInt, ih, add_assoc]

theorem restrict_scale (X : ConstructibleSpace) (A : X.CSet) (a : Int)
    (L : List (Int × X.CSet)) :
    restrictInt X A (scale X a L) = a * restrictInt X A L := by
  induction L with
  | nil => simp [scale, restrictInt]
  | cons w L ih =>
    rcases w with ⟨b, W⟩
    change a * b * X.chi (X.inter W A) + restrictInt X A (scale X a L) =
      a * (b * X.chi (X.inter W A) + restrictInt X A L)
    rw [ih]
    ring

theorem restrict_congr (X : ConstructibleSpace) (A : X.CSet) (L M : List (Int × X.CSet))
    (h : ∀ x, X.mem A x = true → evalComb X L x = evalComb X M x) :
    restrictInt X A L = restrictInt X A M := by
  have h' := restrict_const X (L ++ scale X (-1) M) A 0 (fun x hx => by
    rw [eval_append, eval_scale, h x hx]
    ring)
  rw [restrict_append, restrict_scale] at h'
  linarith

theorem euler_congr (X : ConstructibleSpace) (L M : List (Int × X.CSet))
    (h : ∀ x, evalComb X L x = evalComb X M x) : eulerIntegral X L = eulerIntegral X M := by
  simpa only [restrict_univ] using restrict_congr X X.univ L M (fun x _ => h x)

theorem push_eq {X Y : ConstructibleSpace} (f : Morphism X Y)
    (L : List (Int × X.CSet)) (p : Y.Pt) :
    pushforwardComb f L p = restrictInt X (f.fiber p) L :=
  (restrict_eq X (f.fiber p) L).symm

theorem push_cons {X Y : ConstructibleSpace} (f : Morphism X Y) (a : Int) (W : X.CSet)
    (L : List (Int × X.CSet)) (p : Y.Pt) :
    pushforwardComb f ((a, W) :: L) p = a * X.chi (X.inter W (f.fiber p)) + pushforwardComb f L p := by
  simp [push_eq, restrictInt]

theorem strat_eval (Y : ConstructibleSpace) (ss : List Y.CSet) (c : Y.CSet → Int)
    (p : Y.Pt) (b : Int)
    (hd : ∀ i j (hi : i < ss.length) (hj : j < ss.length),
      i ≠ j → Y.mem (ss[i]'hi) p = true → Y.mem (ss[j]'hj) p = false)
    (hc : ∀ S ∈ ss, Y.mem S p = true → c S = b) :
    evalComb Y (ss.map (fun S => (c S, S))) p =
      if ∃ S ∈ ss, Y.mem S p = true then b else 0 := by
  classical
  induction ss with
  | nil => simp [evalComb]
  | cons S ss ih =>
    have hdt : ∀ i j (hi : i < ss.length) (hj : j < ss.length),
        i ≠ j → Y.mem (ss[i]'hi) p = true → Y.mem (ss[j]'hj) p = false := by
      intro i j hi hj hij hi'
      have hr := hd (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)
      exact hr hi'
    have hct : ∀ T ∈ ss, Y.mem T p = true → c T = b := by
      intro T ht htp
      exact hc T (List.mem_cons_of_mem _ ht) htp
    simp only [List.map_cons, evalComb, ih hdt hct]
    cases hS : Y.mem S p
    · simp [hS]
    · have hn : ¬ ∃ T ∈ ss, Y.mem T p = true := by
        rintro ⟨T, ht, htp⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
        have hh := hd 0 (i + 1) (by simp) (by simp; omega) (by omega) hS
        simp_all
      simp [hS, hc S (by simp) hS, hn]

theorem strat_comb (Y : ConstructibleSpace) (T : Y.CSet)
    (st : Stratification Y T) (c : Y.CSet → Int) (φ : Y.Pt → Int)
    (hc : ∀ S ∈ st.strata, ∀ p, Y.mem S p = true → φ p = c S) (p : Y.Pt) :
    evalComb Y (st.strata.map (fun S => (c S, S))) p =
      if Y.mem T p then φ p else 0 := by
  classical
  rw [strat_eval Y st.strata c p (φ p) (fun i j hi hj hij => st.disjoint i j hi hj hij p)
    (fun S hS hp => (hc S hS p hp).symm)]
  cases h : Y.mem T p
  · have hn : ¬ ∃ S ∈ st.strata, Y.mem S p = true := by
      rintro ⟨S, hs, hsp⟩
      have hh := st.subset S hs p hsp
      simp [h] at hh
    simp [hn]
  · simp [st.cover p h]

theorem push_constructible {X Y : ConstructibleSpace} (f : Morphism X Y)
    (hc : ∀ W, IsConstructible Y (pushforwardComb f [(1, W)])) (L : List (Int × X.CSet)) :
    IsConstructible Y (pushforwardComb f L) := by
  induction L with
  | nil => exact ⟨[], fun p => rfl⟩
  | cons w L ih =>
    rcases w with ⟨a, W⟩
    obtain ⟨M, hM⟩ := hc W
    obtain ⟨N, hN⟩ := ih
    refine ⟨scale Y a M ++ N, fun p => ?_⟩
    rw [eval_append, eval_scale, hM, hN, push_cons]
    simp [push_eq, restrictInt]

theorem push_unique {X Y : ConstructibleSpace} (f : Morphism X Y)
    (Φ : List (Int × X.CSet) → Y.Pt → Int)
    (h0 : ∀ p, Φ [] p = 0)
    (hcons : ∀ a W rest p, Φ ((a, W) :: rest) p = a * Φ [(1, W)] p + Φ rest p)
    (h1 : ∀ W p, Φ [(1, W)] p = X.chi (X.inter W (f.fiber p))) :
    ∀ L p, Φ L p = pushforwardComb f L p := by
  intro L
  induction L with
  | nil => intro p; exact h0 p
  | cons w L ih =>
    rcases w with ⟨a, W⟩
    intro p
    rw [hcons, h1, ih, push_cons]

theorem push_id (X : ConstructibleSpace) (f : Morphism X X)
    (hf : ∀ x, f.toFun x = x) (hchi : ∀ x, X.chi (f.fiber x) = 1)
    (L : List (Int × X.CSet)) (p : X.Pt) :
    pushforwardComb f L p = evalComb X L p := by
  have hmem : ∀ x, X.mem (f.fiber p) x = true ↔ x = p :=
    fun x => by rw [f.mem_fiber, hf]
  induction L with
  | nil => rfl
  | cons w L ih =>
    rcases w with ⟨a, W⟩
    rw [push_cons, ih, evalComb]
    cases hp : X.mem W p
    · have he : X.chi (X.inter W (f.fiber p)) = 0 := by
        apply X.chi_empty_of_forall_false
        intro x
        cases hx : X.mem (f.fiber p) x
        · simp [X.mem_inter, hx]
        · obtain rfl := (hmem x).mp hx
          simp [X.mem_inter, hp]
      simp [he]
    · have he : X.chi (X.inter W (f.fiber p)) = X.chi (f.fiber p) := by
        apply X.chi_ext
        intro x
        cases hx : X.mem (f.fiber p) x
        · simp [X.mem_inter, hx]
        · obtain rfl := (hmem x).mp hx
          simp [X.mem_inter, hp, hx]
      simp [he, hchi]

theorem push_comp (X Y Z : ConstructibleSpace) (f : Morphism X Y) (g : Morphism Y Z)
    (h : Morphism X Z) (L : List (Int × X.CSet)) (z : Z.Pt)
    (Lf : List (Int × Y.CSet))
    (hLf : ∀ y, evalComb Y Lf y = pushforwardComb f L y)
    (hs : ∀ (W : X.CSet),
        ∃ (st : Stratification Y (g.fiber z)) (c : Y.CSet → Int),
          (∀ S ∈ st.strata, ∀ y, Y.mem S y = true → X.chi (X.inter W (f.fiber y)) = c S) ∧
          X.chi (X.inter W (h.fiber z)) =
            eulerIntegral Y (st.strata.map (fun S => (c S, S)))) :
    pushforwardComb h L z = pushforwardComb g Lf z := by
  have hex : ∃ M : List (Int × Y.CSet),
      (∀ y, evalComb Y M y = if Y.mem (g.fiber z) y then pushforwardComb f L y else 0) ∧
      eulerIntegral Y M = pushforwardComb h L z := by
    clear hLf Lf
    induction L with
    | nil => exact ⟨[], fun y => by simp [evalComb, push_eq, restrictInt], rfl⟩
    | cons w L ih =>
      rcases w with ⟨a, W⟩
      obtain ⟨M, hM, hMe⟩ := ih 
      obtain ⟨st, c, hc, he⟩ := hs W
      refine ⟨scale Y a (st.strata.map (fun S => (c S, S))) ++ M, ?_, ?_⟩
      · intro y
        rw [eval_append, eval_scale, strat_comb Y (g.fiber z) st c
          (fun y => X.chi (X.inter W (f.fiber y))) hc y, hM, push_cons]
        split <;> simp
      · rw [← restrict_univ Y (scale Y a (st.strata.map (fun S => (c S, S))) ++ M),
          restrict_append, restrict_scale, restrict_univ, restrict_univ,
          ← he, hMe, push_cons]
  obtain ⟨M, hM, hMe⟩ := hex
  rw [← hMe, push_eq, restrict_eq]
  apply euler_congr
  intro y
  rw [hM, ← hLf]
  clear hLf
  induction Lf with
  | nil => simp [evalComb]
  | cons w Lf ih =>
    rcases w with ⟨a, W⟩
    cases hp : Y.mem (g.fiber z) y <;> simp [evalComb, Y.mem_inter, hp] at ih ⊢ <;> simp_all

end OMA.Aux_mo_230621

open OMA.S_mo_230621 OMA.Aux_mo_230621 in
theorem OMA.solution : type_of% @OMA.S_mo_230621.main := by
  refine ⟨euler_congr, ?_, ?_, @push_constructible, @push_unique, push_id, push_comp⟩
  · intro X Y f
    refine ⟨?_, ?_, ?_⟩
    · intro L M he p
      simp only [push_eq]
      exact restrict_congr X (f.fiber p) L M (fun x _ => he x)
    · intro L M p
      simp only [push_eq, restrict_append]
    · intro W p
      simp [push_eq, restrictInt]
  · intro X Y f W st c hc
    refine ⟨st.strata.map (fun S => (c S, S)), fun p => ?_⟩
    rw [strat_comb Y Y.univ st c (fun y => X.chi (X.inter W (f.fiber y))) hc p]
    simp [Y.mem_univ, push_eq, restrictInt]
