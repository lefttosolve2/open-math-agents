-- Upstream: statements/mo-230621.lean (declaration OMA.S_mo_230621.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_230621
import Mathlib

open OMA.S_mo_230621

namespace SB230621

variable {X : ConstructibleSpace}

def res (X : ConstructibleSpace) (L : List (Int × X.CSet)) (U : X.CSet) : List (Int × X.CSet) :=
  L.map (fun p => (p.1, X.inter p.2 U))

def sc (c : Int) (L : List (Int × X.CSet)) : List (Int × X.CSet) :=
  L.map (fun p => (c * p.1, p.2))

@[simp] lemma ei_nil : eulerIntegral X [] = 0 := rfl
@[simp] lemma ei_cons (a : Int) (W : X.CSet) (L : List (Int × X.CSet)) :
    eulerIntegral X ((a, W) :: L) = a * X.chi W + eulerIntegral X L := rfl
@[simp] lemma ev_nil (x : X.Pt) : evalComb X [] x = 0 := rfl
@[simp] lemma ev_cons (a : Int) (W : X.CSet) (L : List (Int × X.CSet)) (x : X.Pt) :
    evalComb X ((a, W) :: L) x = (if X.mem W x then a else 0) + evalComb X L x := rfl

lemma ei_append (L M : List (Int × X.CSet)) :
    eulerIntegral X (L ++ M) = eulerIntegral X L + eulerIntegral X M := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨a, W⟩ := p
    rw [List.cons_append, ei_cons, ei_cons, ih]; ring

lemma ev_append (L M : List (Int × X.CSet)) (x : X.Pt) :
    evalComb X (L ++ M) x = evalComb X L x + evalComb X M x := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨a, W⟩ := p
    rw [List.cons_append, ev_cons, ev_cons, ih]; ring

lemma ev_sc (c : Int) (L : List (Int × X.CSet)) (x : X.Pt) :
    evalComb X (sc c L) x = c * evalComb X L x := by
  induction L with
  | nil => simp [sc]
  | cons p L ih =>
    obtain ⟨a, W⟩ := p
    have e : sc c ((a, W) :: L) = (c * a, W) :: sc c L := rfl
    rw [e, ev_cons, ev_cons, ih]; split <;> ring

lemma ei_sc (c : Int) (L : List (Int × X.CSet)) :
    eulerIntegral X (sc c L) = c * eulerIntegral X L := by
  induction L with
  | nil => simp [sc]
  | cons p L ih =>
    obtain ⟨a, W⟩ := p
    have e : sc c ((a, W) :: L) = (c * a, W) :: sc c L := rfl
    rw [e, ei_cons, ei_cons, ih]; ring

lemma res_append (L M : List (Int × X.CSet)) (U : X.CSet) :
    res X (L ++ M) U = res X L U ++ res X M U := by simp [res]

lemma res_sc (c : Int) (L : List (Int × X.CSet)) (U : X.CSet) :
    res X (sc c L) U = sc c (res X L U) := by simp [res, sc]

lemma ei_res_split (L : List (Int × X.CSet)) (U W : X.CSet) :
    eulerIntegral X (res X L U) =
      eulerIntegral X (res X L (X.inter U W)) + eulerIntegral X (res X L (X.diff U W)) := by
  induction L with
  | nil => simp [res]
  | cons p L ih =>
    obtain ⟨a, V⟩ := p
    have e : ∀ T, res X ((a, V) :: L) T = (a, X.inter V T) :: res X L T := fun _ => rfl
    rw [e, e, e, ei_cons, ei_cons, ei_cons, ih, X.chi_split (X.inter V U) W,
      X.chi_ext (X.inter (X.inter V U) W) (X.inter V (X.inter U W))
        (by intro x; simp [X.mem_inter, Bool.and_assoc]),
      X.chi_ext (X.diff (X.inter V U) W) (X.inter V (X.diff U W))
        (by intro x; simp [X.mem_inter, X.mem_diff, Bool.and_assoc])]
    ring

lemma key (L : List (Int × X.CSet)) : ∀ (U : X.CSet) (c : Int),
    (∀ x, X.mem U x = true → evalComb X L x = c) → eulerIntegral X (res X L U) = c * X.chi U := by
  induction L with
  | nil =>
    intro U c h
    by_cases hU : ∃ x, X.mem U x = true
    · obtain ⟨x, hx⟩ := hU
      have h1 := h x hx
      rw [ev_nil] at h1
      subst h1
      simp [res]
    · have h0 : X.chi U = 0 := X.chi_empty_of_forall_false U (by
        intro x
        cases hx : X.mem U x
        · rfl
        · exact absurd ⟨x, hx⟩ hU)
      simp [res, h0]
  | cons p L ih =>
    obtain ⟨a, W⟩ := p
    intro U c h
    have e : res X ((a, W) :: L) U = (a, X.inter W U) :: res X L U := rfl
    have h1 : eulerIntegral X (res X L (X.inter U W)) = (c - a) * X.chi (X.inter U W) := by
      apply ih
      intro x hx
      rw [X.mem_inter, Bool.and_eq_true] at hx
      have := h x hx.1
      rw [ev_cons, if_pos hx.2] at this
      omega
    have h2 : eulerIntegral X (res X L (X.diff U W)) = c * X.chi (X.diff U W) := by
      apply ih
      intro x hx
      rw [X.mem_diff, Bool.and_eq_true] at hx
      have hw : X.mem W x = false := by simpa using hx.2
      have := h x hx.1
      rw [ev_cons, hw] at this
      simpa using this
    have h3 : X.chi (X.inter W U) = X.chi (X.inter U W) :=
      X.chi_ext _ _ (by intro x; simp [X.mem_inter, Bool.and_comm])
    rw [e, ei_cons, ei_res_split L U W, h1, h2, h3, X.chi_split U W]
    ring

lemma wd (L₁ L₂ : List (Int × X.CSet)) (U : X.CSet)
    (h : ∀ x, X.mem U x = true → evalComb X L₁ x = evalComb X L₂ x) :
    eulerIntegral X (res X L₁ U) = eulerIntegral X (res X L₂ U) := by
  have := key (L₁ ++ sc (-1) L₂) U 0 (by intro x hx; rw [ev_append, ev_sc, h x hx]; ring)
  rw [res_append, ei_append, res_sc, ei_sc] at this
  linarith

lemma ei_res_sub (L : List (Int × X.CSet)) (U : X.CSet)
    (hs : ∀ p ∈ L, ∀ y, X.mem p.2 y = true → X.mem U y = true) :
    eulerIntegral X (res X L U) = eulerIntegral X L := by
  induction L with
  | nil => simp [res]
  | cons p L ih =>
    obtain ⟨a, V⟩ := p
    have e : res X ((a, V) :: L) U = (a, X.inter V U) :: res X L U := rfl
    rw [e, ei_cons, ei_cons, ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))]
    have hV := hs (a, V) List.mem_cons_self
    rw [X.chi_ext (X.inter V U) V (by
      intro y
      rw [X.mem_inter]
      cases hy : X.mem V y
      · rfl
      · simp [hV y hy])]

lemma ei_res_univ (L : List (Int × X.CSet)) : eulerIntegral X (res X L X.univ) = eulerIntegral X L :=
  ei_res_sub L X.univ (fun _ _ y _ => X.mem_univ y)

variable {Y : ConstructibleSpace}

lemma pf_eq (f : Morphism X Y) (L : List (Int × X.CSet)) (p : Y.Pt) :
    pushforwardComb f L p = eulerIntegral X (res X L (f.fiber p)) := rfl

lemma pf_cons (f : Morphism X Y) (a : Int) (W : X.CSet) (L : List (Int × X.CSet)) (p : Y.Pt) :
    pushforwardComb f ((a, W) :: L) p = a * X.chi (X.inter W (f.fiber p)) + pushforwardComb f L p :=
  rfl

lemma pf_nil (f : Morphism X Y) (p : Y.Pt) : pushforwardComb f [] p = 0 := rfl

lemma pf_single (f : Morphism X Y) (W : X.CSet) (p : Y.Pt) :
    pushforwardComb f [(1, W)] p = X.chi (X.inter W (f.fiber p)) := by
  rw [pf_cons, pf_nil]; ring

lemma strat_zero (l : List Y.CSet) (c : Y.CSet → Int) (y : Y.Pt)
    (h : ∀ S ∈ l, Y.mem S y = false) : evalComb Y (l.map (fun S => (c S, S))) y = 0 := by
  induction l with
  | nil => rfl
  | cons S l ih =>
    simp only [List.map_cons, ev_cons]
    rw [h S List.mem_cons_self, ih (fun T hT => h T (List.mem_cons_of_mem _ hT))]
    simp

lemma strat_eval (l : List Y.CSet)
    (hl : l.Pairwise (fun A B => ∀ y, Y.mem A y = true → Y.mem B y = false))
    (c : Y.CSet → Int) (y : Y.Pt) (v : Int) (hv : ∀ S ∈ l, Y.mem S y = true → c S = v)
    (hy : ∃ S ∈ l, Y.mem S y = true) : evalComb Y (l.map (fun S => (c S, S))) y = v := by
  induction l with
  | nil => obtain ⟨S, hS, _⟩ := hy; simp at hS
  | cons S l ih =>
    rw [List.pairwise_cons] at hl
    simp only [List.map_cons, ev_cons]
    by_cases hS : Y.mem S y = true
    · rw [if_pos hS, hv S List.mem_cons_self hS,
        strat_zero l c y (fun T hT => hl.1 T hT y hS)]
      simp
    · have hS' : Y.mem S y = false := by simpa using hS
      rw [hS', ih hl.2 (fun T hT => hv T (List.mem_cons_of_mem _ hT))]
      · simp
      · obtain ⟨T, hT, hTy⟩ := hy
        rcases List.mem_cons.mp hT with rfl | hT'
        · exact absurd hTy hS
        · exact ⟨T, hT', hTy⟩

lemma st_pw {T : Y.CSet} (st : Stratification Y T) :
    st.strata.Pairwise (fun A B => ∀ y, Y.mem A y = true → Y.mem B y = false) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij y hy
  exact st.disjoint i j hi hj (by omega) y hy

lemma comp_aux {Z : ConstructibleSpace} (f : Morphism X Y) (g : Morphism Y Z) (h : Morphism X Z)
    (z : Z.Pt)
    (hyp : ∀ (W : X.CSet), ∃ (st : Stratification Y (g.fiber z)) (c : Y.CSet → Int),
          (∀ S ∈ st.strata, ∀ y, Y.mem S y = true → X.chi (X.inter W (f.fiber y)) = c S) ∧
          X.chi (X.inter W (h.fiber z)) = eulerIntegral Y (st.strata.map (fun S => (c S, S))))
    (L : List (Int × X.CSet)) :
    ∃ M : List (Int × Y.CSet),
      (∀ y, Y.mem (g.fiber z) y = true → evalComb Y M y = pushforwardComb f L y) ∧
      eulerIntegral Y (res Y M (g.fiber z)) = pushforwardComb h L z := by
  induction L with
  | nil => exact ⟨[], fun y _ => rfl, rfl⟩
  | cons p L ih =>
    obtain ⟨a, W⟩ := p
    obtain ⟨M, hM1, hM2⟩ := ih
    obtain ⟨st, c, hc, hchi⟩ := hyp W
    refine ⟨sc a (st.strata.map (fun S => (c S, S))) ++ M, ?_, ?_⟩
    · intro y hy
      rw [ev_append, ev_sc, hM1 y hy, pf_cons,
        strat_eval st.strata (st_pw st) c y (X.chi (X.inter W (f.fiber y)))
          (fun S hS hSy => (hc S hS y hSy).symm) (st.cover y hy)]
    · rw [res_append, ei_append, res_sc, ei_sc, hM2, pf_cons, ei_res_sub, hchi]
      intro q hq y hy
      obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hq
      exact st.subset S hS y hy

end SB230621

open SB230621 in
theorem OMA.solution : type_of% @OMA.S_mo_230621.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X L₁ L₂ h
    rw [← ei_res_univ L₁, ← ei_res_univ L₂]
    exact wd L₁ L₂ X.univ (fun x _ => h x)
  · intro X Y f
    refine ⟨?_, ?_, ?_⟩
    · intro L₁ L₂ h p
      rw [pf_eq, pf_eq]
      exact wd L₁ L₂ _ (fun x _ => h x)
    · intro L₁ L₂ p
      rw [pf_eq, pf_eq, pf_eq, res_append, ei_append]
    · intro W p
      exact pf_single f W p
  · intro X Y f W st c hc
    refine ⟨st.strata.map (fun S => (c S, S)), fun p => ?_⟩
    rw [pf_single]
    exact strat_eval st.strata (st_pw st) c p _ (fun S hS hSp => (hc S hS p hSp).symm)
      (st.cover p (Y.mem_univ p))
  · intro X Y f hW L
    induction L with
    | nil => exact ⟨[], fun p => (pf_nil f p).symm⟩
    | cons q L ih =>
      obtain ⟨a, W⟩ := q
      obtain ⟨M, hM⟩ := hW W
      obtain ⟨N, hN⟩ := ih
      refine ⟨sc a M ++ N, fun p => ?_⟩
      rw [ev_append, ev_sc, hM p, hN p, pf_single, pf_cons]
  · intro X Y f Φ h0 h1 h2 L p
    induction L with
    | nil => rw [h0, pf_nil]
    | cons q L ih =>
      obtain ⟨a, W⟩ := q
      rw [h1, ih, h2, pf_cons]
  · intro X idM hid hchi L x
    induction L with
    | nil => rfl
    | cons q L ih =>
      obtain ⟨a, W⟩ := q
      rw [pf_cons, ev_cons, ih]
      have hF : ∀ y, X.mem (idM.fiber x) y = true ↔ y = x := by
        intro y; rw [idM.mem_fiber, hid]
      by_cases hW : X.mem W x = true
      · rw [if_pos hW, X.chi_ext (X.inter W (idM.fiber x)) (idM.fiber x) (by
          intro y
          rw [X.mem_inter]
          cases hy : X.mem (idM.fiber x) y
          · simp
          · have := (hF y).mp hy
            subst this
            simp [hW]), hchi x]
        ring
      · rw [if_neg hW, X.chi_empty_of_forall_false (X.inter W (idM.fiber x)) (by
          intro y
          rw [X.mem_inter]
          cases hy : X.mem (idM.fiber x) y
          · simp
          · have := (hF y).mp hy
            subst this
            simpa using hW)]
        ring
  · intro X Y Z f g h L z Lf hLf hyp
    obtain ⟨M, hM1, hM2⟩ := comp_aux f g h z hyp L
    rw [← hM2, pf_eq]
    exact wd M Lf _ (fun y hy => by rw [hM1 y hy, hLf y])
