import OMAStatements.S_mo_356093

namespace OMA.MO356093
open Finset
open scoped BigOperators
noncomputable section

private def avg {E : Type*} (R : Finset E) (f : Finset E → ℝ) : ℝ :=
  R.powerset.expect f

private theorem avg_split {E : Type*} [DecidableEq E] {e : E} {R : Finset E}
    (he : e ∈ R) (f : Finset E → ℝ) :
    avg R f = (avg (R.erase e) f + avg (R.erase e) (fun S => f (insert e S))) / 2 := by
  conv_lhs => rw [← insert_erase he]
  have hne : e ∉ R.erase e := notMem_erase _ _
  unfold avg expect
  rw [sum_powerset_insert hne, card_powerset, card_insert_of_notMem hne, pow_succ,
    card_powerset]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, NNRat.smul_def,
    NNRat.cast_inv, NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_ofNat]
  field_simp

private theorem avg_congr {E : Type*} {R : Finset E} {f g : Finset E → ℝ}
    (h : ∀ S ⊆ R, f S = g S) : avg R f = avg R g :=
  expect_congr rfl fun S hS => h S (mem_powerset.mp hS)

private theorem avg_const {E : Type*} (R : Finset E) (c : ℝ) : avg R (fun _ => c) = c :=
  expect_const ⟨∅, by simp⟩ c

private theorem avg_add {E : Type*} (R : Finset E) (f g : Finset E → ℝ) :
    avg R (fun S => f S + g S) = avg R f + avg R g :=
  expect_add_distrib _ _ _

private theorem avg_sub {E : Type*} (R : Finset E) (f g : Finset E → ℝ) :
    avg R (fun S => f S - g S) = avg R f - avg R g :=
  expect_sub_distrib _ _ _

private theorem avg_mul {E : Type*} (R : Finset E) (f : Finset E → ℝ) (c : ℝ) :
    avg R (fun S => f S * c) = avg R f * c :=
  (expect_mul _ _ _).symm

private def sign {E : Type*} [DecidableEq E] (e : E) (S : Finset E) : ℝ :=
  if e ∈ S then 1 else -1

private def fullScore {E : Type*} [DecidableEq E] (R S : Finset E) : ℝ :=
  ∑ e ∈ R, sign e S

private theorem avg_fullScore {E : Type*} [DecidableEq E] (R : Finset E) :
    avg R (fullScore R) = 0 := by
  change (R.powerset.expect fun S => ∑ e ∈ R, sign e S) = 0
  rw [expect_sum_comm]
  apply sum_eq_zero
  intro e he
  change avg R (sign e) = 0
  rw [avg_split he]
  have hn : avg (R.erase e) (sign e) = -1 := by
    rw [← avg_const (R.erase e) (-1)]
    exact avg_congr fun S hS => if_neg (fun h => notMem_erase e R (hS h))
  have hp : avg (R.erase e) (fun S => sign e (insert e S)) = 1 := by
    simp only [sign, mem_insert_self, if_true, avg_const]
  rw [hn, hp]
  norm_num

private theorem fullScore_absent {E : Type*} [DecidableEq E] {R S : Finset E} {e : E}
    (he : e ∈ R) (hS : S ⊆ R.erase e) :
    fullScore R S = fullScore (R.erase e) S - 1 := by
  have h : e ∉ S := fun h => notMem_erase e R (hS h)
  conv_lhs => rw [← insert_erase he]
  rw [fullScore, sum_insert (notMem_erase e R), sign, if_neg h, fullScore]
  ring

private theorem fullScore_present {E : Type*} [DecidableEq E] {R S : Finset E} {e : E}
    (he : e ∈ R) :
    fullScore R (insert e S) = fullScore (R.erase e) S + 1 := by
  conv_lhs => rw [← insert_erase he]
  rw [fullScore, sum_insert (notMem_erase e R), sign, if_pos (mem_insert_self e S),
    fullScore]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro x hx
  have hxe := (mem_erase.mp hx).1
  simp [sign, hxe]

/-- The right branch corresponds to a retained edge. -/
private inductive QueryTree (E : Type*) where
  | leaf (answer : Bool)
  | node (edge : E) (absent present : QueryTree E)

namespace QueryTree
variable {E : Type*} [DecidableEq E]

private def valid : QueryTree E → Finset E → ℕ → Prop
  | .leaf _, _, _ => True
  | .node e l r, R, budget =>
      e ∈ R ∧ 0 < budget ∧ valid l (R.erase e) budget ∧ valid r (R.erase e) (budget - 1)

private def eval : QueryTree E → Finset E → ℝ
  | .leaf b, _ => if b then 1 else 0
  | .node e l r, S => if e ∈ S then eval r (S.erase e) else eval l (S.erase e)

private def score : QueryTree E → Finset E → ℝ
  | .leaf _, _ => 0
  | .node e l r, S => if e ∈ S then score r (S.erase e) + 1 else score l (S.erase e) - 1

private theorem outcomes {R : Finset E} {e : E} (he : e ∈ R)
    (f : Finset E → ℝ) (g₀ g₁ : Finset E → ℝ)
    (h : ∀ S ⊆ R.erase e, f S = g₀ S ∧ f (insert e S) = g₁ S) :
    avg R f = (avg (R.erase e) g₀ + avg (R.erase e) g₁) / 2 := by
  rw [avg_split he f, avg_congr (fun S hS => (h S hS).1),
    avg_congr (fun S hS => (h S hS).2)]

private theorem score_mean_variance (t : QueryTree E) (R : Finset E) (budget : ℕ)
    (h : t.valid R budget) :
    avg R t.score = 0 ∧ avg R (fun S => t.score S ^ 2) ≤ 2 * (budget : ℝ) := by
  induction t generalizing R budget with
  | leaf b => simp [score, avg_const]
  | node e l r hl hr =>
    obtain ⟨he, hb, hav, hpv⟩ := h
    obtain ⟨hlo, hl₂⟩ := hl _ _ hav
    obtain ⟨hro, hr₂⟩ := hr _ _ hpv
    have hb' : ((budget - 1 : ℕ) : ℝ) = (budget : ℝ) - 1 :=
      by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hbranches {S : Finset E} (hS : S ⊆ R.erase e) :
        (node e l r).score S = l.score S - 1 ∧
          (node e l r).score (insert e S) = r.score S + 1 := by
      have hn : e ∉ S := fun h => notMem_erase e R (hS h)
      simp [score, hn, erase_eq_of_notMem]
    constructor
    · rw [outcomes he (node e l r).score (fun S => l.score S - 1)
        (fun S => r.score S + 1) (fun S hS => hbranches (S := S) hS), avg_sub, avg_add,
        avg_const, hlo, hro]
      norm_num
    · rw [outcomes he _ (fun S => (l.score S - 1)^2)
        (fun S => (r.score S + 1)^2) (fun S hS =>
          ⟨congrArg (fun x : ℝ => x ^ 2) (hbranches (S := S) hS).1,
            congrArg (fun x : ℝ => x ^ 2) (hbranches (S := S) hS).2⟩)]
      have h₀ : avg (R.erase e) (fun S => (l.score S - 1)^2) =
          avg (R.erase e) (fun S => l.score S ^ 2) + 1 := by
        rw [avg_congr (g := fun S => (l.score S ^ 2 - l.score S * 2) + 1)
          (fun _ _ => by ring), avg_add, avg_sub, avg_mul, avg_const, hlo]
        ring
      have h₁ : avg (R.erase e) (fun S => (r.score S + 1)^2) =
          avg (R.erase e) (fun S => r.score S ^ 2) + 1 := by
        rw [avg_congr (g := fun S => (r.score S ^ 2 + r.score S * 2) + 1)
          (fun _ _ => by ring), avg_add, avg_add, avg_mul, avg_const, hro]
        ring
      rw [hb'] at hr₂
      rw [h₀, h₁]
      linarith

private theorem score_correlation (t : QueryTree E) (R : Finset E) (budget : ℕ)
    (h : t.valid R budget) :
    avg R (fun S => t.eval S * fullScore R S) = avg R (fun S => t.eval S * t.score S) := by
  induction t generalizing R budget with
  | leaf b =>
    cases b
    · simp [eval, score, avg_const]
    · simp [eval, score, avg_const, avg_fullScore]
  | node e l r hl hr =>
    obtain ⟨he, _, hvl, hvr⟩ := h
    have h₀ := hl _ _ hvl
    have h₁ := hr _ _ hvr
    have hn {S : Finset E} (hS : S ⊆ R.erase e) : e ∉ S :=
      fun h => notMem_erase e R (hS h)
    rw [outcomes he _ (fun S => l.eval S * (fullScore (R.erase e) S - 1))
      (fun S => r.eval S * (fullScore (R.erase e) S + 1))]
    · rw [outcomes he _ (fun S => l.eval S * (l.score S - 1))
        (fun S => r.eval S * (r.score S + 1))]
      · simp only [mul_sub, mul_add, mul_one, avg_sub, avg_add, h₀, h₁]
      · intro S hS
        simp [eval, score, hn hS, erase_eq_of_notMem]
    · intro S hS
      simp [eval, hn hS, erase_eq_of_notMem,
        fullScore_absent he hS, fullScore_present he]

end QueryTree

section Graph
open OMA.S_mo_356093
open Classical

variable {n m : ℕ}

private def joins (ends : Fin m → Fin n × Fin n) (e : Fin m) (u v : Fin n) : Prop :=
  ends e = (u, v) ∨ ends e = (v, u)

private theorem joins_symm {ends : Fin m → Fin n × Fin n} {e : Fin m} {u v : Fin n}
    (h : joins ends e u v) : joins ends e v u := h.symm

private def reached (ends : Fin m → Fin n × Fin n) (T : Finset (Fin n))
    (S : Finset (Fin m)) (b : Fin n) : Prop :=
  ∃ a ∈ T, ConnectedBy ends S a b

private theorem reached_seed {ends : Fin m → Fin n × Fin n} {T : Finset (Fin n)}
    {S : Finset (Fin m)} {a : Fin n} (ha : a ∈ T) : reached ends T S a :=
  ⟨a, ha, Relation.ReflTransGen.refl⟩

private theorem reached_step {ends : Fin m → Fin n × Fin n} {T : Finset (Fin n)}
    {S : Finset (Fin m)} {e : Fin m} {u v : Fin n}
    (h : reached ends T S u) (he : e ∈ S) (hj : joins ends e u v) :
    reached ends T S v := by
  obtain ⟨a, ha, hu⟩ := h
  exact ⟨a, ha, hu.tail ⟨e, he, hj⟩⟩

private theorem reached_induction {ends : Fin m → Fin n × Fin n} {T : Finset (Fin n)}
    {S : Finset (Fin m)} {b : Fin n} {P : Fin n → Prop}
    (hseed : ∀ a ∈ T, P a)
    (hstep : ∀ e ∈ S, ∀ u v, joins ends e u v → P u → P v)
    (h : reached ends T S b) : P b := by
  obtain ⟨a, ha, h⟩ := h
  change Relation.ReflTransGen (fun u v => ∃ e ∈ S, joins ends e u v) a b at h
  induction h with
  | refl => exact hseed a ha
  | @tail u v _ huv ihu =>
    obtain ⟨e, he, hj⟩ := huv
    exact hstep e he u v hj ihu

private theorem reached_contract {ends : Fin m → Fin n × Fin n} {T : Finset (Fin n)}
    {S : Finset (Fin m)} {e : Fin m} {u v b : Fin n}
    (he : e ∈ S) (hu : u ∈ T) (hj : joins ends e u v) :
    reached ends T S b ↔ reached ends (insert v T) (S.erase e) b := by
  constructor
  · apply reached_induction
    · intro a ha
      exact reached_seed (mem_insert_of_mem ha)
    · intro f hf x y hxy hx
      by_cases hfe : f = e
      · subst f
        have hy : y = u ∨ y = v := by
          rcases hxy with hxy | hyx <;> rcases hj with huv | hvu
          · exact Or.inr (congrArg Prod.snd (hxy.symm.trans huv))
          · exact Or.inl (congrArg Prod.snd (hxy.symm.trans hvu))
          · exact Or.inl (congrArg Prod.fst (hyx.symm.trans huv))
          · exact Or.inr (congrArg Prod.fst (hyx.symm.trans hvu))
        rcases hy with rfl | rfl
        · exact reached_seed (mem_insert_of_mem hu)
        · exact reached_seed (mem_insert_self _ _)
      · exact reached_step hx (mem_erase.mpr ⟨hfe, hf⟩) hxy
  · apply reached_induction
    · intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact reached_step (reached_seed hu) he hj
      · exact reached_seed ha
    · intro f hf x y hxy hx
      exact reached_step hx (mem_erase.mp hf).2 hxy

/-- A still unqueried edge with exactly one endpoint in the reached set. -/
private structure Frontier (ends : Fin m → Fin n × Fin n) (R : Finset (Fin m))
    (T : Finset (Fin n)) where
  edge : Fin m
  inside : Fin n
  outside : Fin n
  edge_mem : edge ∈ R
  inside_mem : inside ∈ T
  outside_notMem : outside ∉ T
  connects : joins ends edge inside outside

private def explore (ends : Fin m → Fin n × Fin n) (R : Finset (Fin m))
    (T : Finset (Fin n)) (b : Fin n) : QueryTree (Fin m) :=
  if h : Nonempty (Frontier ends R T) then
    let q := Classical.choice h
    .node q.edge (explore ends (R.erase q.edge) T b)
      (explore ends (R.erase q.edge) (insert q.outside T) b)
  else .leaf (decide (b ∈ T))
termination_by R.card
decreasing_by all_goals exact card_erase_lt_of_mem q.edge_mem

private theorem exploration_valid (ends : Fin m → Fin n × Fin n)
    (R : Finset (Fin m)) (T : Finset (Fin n)) (b : Fin n) (budget : ℕ)
    (hbudget : n ≤ T.card + budget) :
    (explore ends R T b).valid R budget := by
  rw [explore]
  split
  · rename_i h
    let q := Classical.choice h
    change (QueryTree.node q.edge _ _).valid R budget
    have hinsert : (insert q.outside T).card = T.card + 1 :=
      card_insert_of_notMem q.outside_notMem
    have hle : (insert q.outside T).card ≤ n := by
      simpa using (card_le_univ (s := insert q.outside T))
    have hpos : 0 < budget := by omega
    exact ⟨q.edge_mem, hpos, exploration_valid ends _ T b budget hbudget,
      exploration_valid ends _ (insert q.outside T) b (budget - 1) (by omega)⟩
  · trivial
termination_by R.card
decreasing_by all_goals exact card_erase_lt_of_mem q.edge_mem

private theorem exploration_correct (ends : Fin m → Fin n × Fin n)
    (R : Finset (Fin m)) (T : Finset (Fin n)) (b : Fin n)
    (S : Finset (Fin m)) (hS : S ⊆ R) :
    (explore ends R T b).eval S = if reached ends T S b then 1 else 0 := by
  rw [explore]
  split
  · rename_i h
    let q := Classical.choice h
    change (QueryTree.node q.edge (explore ends (R.erase q.edge) T b)
      (explore ends (R.erase q.edge) (insert q.outside T) b)).eval S = _
    have hsub : S.erase q.edge ⊆ R.erase q.edge := erase_subset_erase _ hS
    by_cases he : q.edge ∈ S
    · rw [QueryTree.eval, if_pos he,
        exploration_correct ends _ (insert q.outside T) b _ hsub,
        reached_contract he q.inside_mem q.connects]
    · rw [QueryTree.eval, if_neg he, exploration_correct ends _ T b _ hsub,
        erase_eq_of_notMem he]
  · rename_i h
    have hclosed : reached ends T S b ↔ b ∈ T := by
      refine ⟨reached_induction (fun _ ha => ha) ?_, reached_seed⟩
      intro e he u v huv hu
      by_contra hv
      exact h ⟨⟨e, u, v, hS he, hu, hv, huv⟩⟩
    simp [QueryTree.eval, hclosed]
termination_by R.card
decreasing_by all_goals exact card_erase_lt_of_mem q.edge_mem

end Graph

open Classical
open OMA.S_mo_356093

private def indicator {E : Type*} (P : Finset E → Prop) (S : Finset E) : ℝ :=
  if P S then 1 else 0

private def pivot {E : Type*} [DecidableEq E]
    (P : Finset E → Prop) (e : E) (S : Finset E) : ℝ :=
  if e ∈ S ∧ P S ∧ ¬ P (S.erase e) then 1 else 0

private theorem avg_pivot {E : Type*} [DecidableEq E] {R : Finset E} {e : E}
    (he : e ∈ R) (P : Finset E → Prop) (hP : Monotone P) :
    avg R (pivot P e) = avg R (fun S => indicator P S * sign e S) := by
  have hn {S : Finset E} (hS : S ⊆ R.erase e) : e ∉ S :=
    fun h => notMem_erase e R (hS h)
  have hpiv : ∀ S ⊆ R.erase e, pivot P e S = 0 ∧
      pivot P e (insert e S) = indicator P (insert e S) - indicator P S := by
    intro S hS
    constructor
    · simp [pivot, hn hS]
    · have hdel : (insert e S).erase e = S := erase_insert (hn hS)
      rw [pivot, hdel]
      have hmono : P S → P (insert e S) := hP (subset_insert _ _)
      simp only [mem_insert_self, true_and, indicator]
      by_cases h₀ : P S <;> by_cases h₁ : P (insert e S)
      · simp [h₀, h₁]
      · exact (h₁ (hmono h₀)).elim
      · simp [h₀, h₁]
      · simp [h₀, h₁]
  rw [QueryTree.outcomes he (pivot P e) (fun _ => 0)
    (fun S => indicator P (insert e S) - indicator P S) hpiv]
  rw [QueryTree.outcomes he (fun S => indicator P S * sign e S)
    (fun S => 0 - indicator P S) (fun S => indicator P (insert e S))]
  · rw [avg_const, avg_sub, avg_sub, avg_const]
    ring
  · intro S hS
    simp [sign, hn hS]

private theorem connection_mono {n m : ℕ} (ends : Fin m → Fin n × Fin n) (a b : Fin n) :
    Monotone (fun S => ConnectedBy ends S a b) := by
  intro S R hSR h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hv ih =>
    obtain ⟨e, he, hj⟩ := hv
    exact ih.tail ⟨e, hSR he, hj⟩

private theorem bridge_correlation {n m : ℕ} (ends : Fin m → Fin n × Fin n)
    (R : Finset (Fin m)) (a b : Fin n) :
    avg R (fun S => (bridgeCount ends S a b : ℝ)) =
      avg R (fun S => indicator (fun U => ConnectedBy ends U a b) S * fullScore R S) := by
  let P : Finset (Fin m) → Prop := fun S => ConnectedBy ends S a b
  change avg R (fun S => (bridgeCount ends S a b : ℝ)) =
    avg R (fun S => indicator P S * fullScore R S)
  have hcount : ∀ S ⊆ R, (bridgeCount ends S a b : ℝ) = ∑ e ∈ R, pivot P e S := by
    intro S hS
    unfold bridgeCount
    rw [natCast_card_filter]
    rw [← sum_subset hS (fun e _ he => by simp [pivot, he])]
    exact sum_congr rfl fun e he => by simp [pivot, P, he]
  rw [avg_congr hcount]
  simp only [avg, fullScore, mul_sum, expect_sum_comm]
  refine sum_congr rfl ?_
  intro e he
  exact avg_pivot he P (connection_mono ends a b)

private theorem bridge_bound {n m : ℕ} (ends : Fin m → Fin n × Fin n) (a b : Fin n) :
    expectedBridgeCount ends a b ≤ Real.sqrt ((n : ℝ) / 2) := by
  let R : Finset (Fin m) := univ
  let t := explore ends R {a} b
  have hnorm : expectedBridgeCount ends a b = avg R (fun S => (bridgeCount ends S a b : ℝ)) := by
    have h := card_mul_expect R.powerset (fun S => (bridgeCount ends S a b : ℝ))
    change (R.powerset.card : ℝ) * avg R _ = _ at h
    simp only [R, card_powerset, card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h
    unfold expectedBridgeCount
    rw [← h]
    field_simp <;> rfl
  have hvalid : t.valid R n := exploration_valid ends R {a} b n (Nat.le_add_left _ _)
  have heval (S : Finset (Fin m)) (hS : S ⊆ R) :
      t.eval S = indicator (fun U => ConnectedBy ends U a b) S := by
    change (explore ends R {a} b).eval S = _
    rw [exploration_correct ends R {a} b S hS]
    unfold indicator reached
    simp
  rw [hnorm, bridge_correlation]
  rw [avg_congr (g := fun S => t.eval S * fullScore R S) (fun S hS => by rw [heval S hS]),
    QueryTree.score_correlation t R n hvalid]
  obtain ⟨hmean, hvar⟩ := QueryTree.score_mean_variance t R n hvalid
  have hcenter :
      avg R (fun S => (t.eval S - 1 / 2) * t.score S) =
        avg R (fun S => t.eval S * t.score S) := by
    rw [avg_congr (g := fun S => t.eval S * t.score S - t.score S * (1/2))
      (fun _ _ => by ring), avg_sub, avg_mul, hmean]
    ring
  have hsquare : avg R (fun S => (t.eval S - 1 / 2)^2) = 1 / 4 := by
    rw [← avg_const R (1/4)]
    apply avg_congr
    intro S hS
    rw [heval S hS]
    unfold indicator
    split <;> norm_num
  have hcauchy := expect_mul_sq_le_sq_mul_sq R.powerset (fun S => t.eval S - 1/2) t.score
  change (avg R (fun S => (t.eval S - 1 / 2) * t.score S))^2 ≤
    avg R (fun S => (t.eval S - 1 / 2)^2) * avg R (fun S => t.score S ^ 2) at hcauchy
  rw [hcenter, hsquare] at hcauchy
  have hsq : (avg R (fun S => t.eval S * t.score S))^2 ≤ (n : ℝ) / 2 := by linarith
  exact Real.le_sqrt_of_sq_le hsq

end
end OMA.MO356093

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_356093.main := by
  refine ⟨fun n => Real.sqrt ((n : ℝ) / 2), ?_, fun _ _ ends a b => ?_⟩
  · have hs : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have h := (tendsto_inv_atTop_zero.comp hs).const_mul (Real.sqrt (2⁻¹ : ℝ))
    simp only [mul_zero] at h
    apply h.congr
    intro n
    change Real.sqrt (2⁻¹ : ℝ) * (Real.sqrt (n : ℝ))⁻¹ =
      Real.sqrt ((n : ℝ) / 2) / (n : ℝ)
    rw [div_eq_mul_inv (n : ℝ) 2, mul_comm (n : ℝ), Real.sqrt_mul (by norm_num),
      mul_div_assoc, Real.sqrt_div_self]
  · exact OMA.MO356093.bridge_bound ends a b

