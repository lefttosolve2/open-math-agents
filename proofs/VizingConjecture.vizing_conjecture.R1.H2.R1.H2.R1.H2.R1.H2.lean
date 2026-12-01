import OMAReductions.R_VizingConjecture_vizing_conjecture_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# The local lemma: Brešar's case analysis in fibre form

Credit: @mht77

Step H2 of the reduction for Vizing's inequality when `γ(G) = 3` (Sun 2004; shorter proof by
Brešar 2015). The ordering argument (witness scheduling, step H1) is our repair of a step the
published proof leaves unjustified; this file supplies the local data it needs.

Write `v = (a, b, c)`. Each vertex `x` gets a colour set `τ x`: `{i}` for `x = v i`, otherwise
the indices of the `v i` adjacent to `x`. `U y` is the set of colours `i` such that no point of
`W` over the closed neighbourhood of `y` has `τ = {i}`. A colour set is admissible for `y` if it
has `min(|W y|, 3)` elements and meets `τ x` for every `x ∈ W y`; `L y` keeps the admissible
sets meeting `U y` (all of them if `U y` is empty). A fibre is static if some set of `L y`
contains `U y`. A non-static fibre has one or two points, `|U y| ≥ 2`, and `L y` is the set of
singletons `{e}` (one point) or complements of points `e` (two points) with `e ∈ U y`. It is
late if it has one point, `U y` is everything and all neighbours have at most one point, or it
has two points outside `{a, b, c}`, `|U y| = 2` and only static neighbours. Every other
non-static fibre gets a witness: a neighbour containing a point with `τ` equal to `U y`, a
neighbour with two points, a neighbour with a point, or a non-static neighbour, according to
the case. Late fibres are finished as in Brešar's third step.
-/

open Finset SimpleGraph

namespace OMA

section
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  (G : SimpleGraph α) (H : SimpleGraph β) (W : β → Finset α) (a b c : α)

def q60 : Fin 3 → α := ![a, b, c]

open Classical in
noncomputable def q59 (x : α) : Finset (Fin 3) :=
  if x = a then {0} else if x = b then {1} else if x = c then {2} else
    univ.filter fun i => G.Adj x (q60 a b c i)

open Classical in
noncomputable def q64 (y : β) : Finset (Fin 3) :=
  univ.filter fun i => ∀ y', (y' = y ∨ H.Adj y y') → ∀ x ∈ W y', q59 G a b c x ≠ {i}

open Classical in
noncomputable def q61 (y : β) : Finset (Finset (Fin 3)) :=
  univ.filter fun S => S.card = min (W y).card 3 ∧ ∀ x ∈ W y, (S ∩ q59 G a b c x).Nonempty

open Classical in
noncomputable def q63 (y : β) : Finset (Finset (Fin 3)) :=
  (q61 G W a b c y).filter fun S => q64 G H W a b c y = ∅ ∨ (S ∩ q64 G H W a b c y).Nonempty

def q25 (y : β) : Prop := ∃ S ∈ q63 G H W a b c y, q64 G H W a b c y ⊆ S

def q39 (y : β) : Prop := ¬ q25 G H W a b c y ∧
  (((W y).card = 1 ∧ q64 G H W a b c y = univ ∧ ∀ y', H.Adj y y' → (W y').card ≤ 1) ∨
   ((W y).card = 2 ∧ (∀ x ∈ W y, x ≠ a ∧ x ≠ b ∧ x ≠ c) ∧ (q64 G H W a b c y).card = 2 ∧
     ∀ y', H.Adj y y' → q25 G H W a b c y'))

open Classical in
noncomputable def q58 (y : β) : Fin 3 :=
  if q25 G H W a b c y then 0 else if q39 G H W a b c y then 2 else 1

def q45 (y y' : β) : Prop :=
  H.Adj y y' ∧ q58 G H W a b c y' ≠ 2 ∧
    (∀ s' ∈ q63 G H W a b c y', ∃ s ∈ q63 G H W a b c y, q64 G H W a b c y ⊆ s ∪ s') ∧
    (q58 G H W a b c y' = 1 → ∃ s ∈ q63 G H W a b c y, ∃ s' ∈ q63 G H W a b c y',
      q64 G H W a b c y ∪ q64 G H W a b c y' ⊆ s ∪ s')

open Classical in
noncomputable def q62 (y : β) : β :=
  if h : ∃ y', q45 G H W a b c y y' then h.choose else y

lemma q40 (T : Finset (Fin 3)) (k : Fin 3) (h0 : T ≠ ∅) (hk : k ∉ T)
    (h : ∀ i, i ≠ k → T ≠ {i}) : T = univ.erase k := by
  revert T k; decide

lemma q22 (s : Finset (Fin 3)) (h : s.card = 2) : ∃ d, s = univ.erase d := by
  revert s; decide

lemma q2 (d : Fin 3) : (univ.erase d).card = 2 := by
  revert d; decide

lemma q35 (T : Finset (Fin 3)) (d : Fin 3) (h0 : T ≠ ∅) (h1 : T ≠ {d}) :
    (univ.erase d ∩ T).Nonempty := by
  revert T d; decide

lemma q27 (U : Finset (Fin 3)) (d : Fin 3) (h : 2 ≤ U.card) :
    (univ.erase d ∩ U).Nonempty := by
  revert U d; decide

lemma q47 (U : Finset (Fin 3)) (h : U.card ≤ 1) :
    ∃ d1 d2, d1 ≠ d2 ∧ d1 ∉ U ∧ d2 ∉ U := by
  revert U; decide

lemma q28 (e f g : Fin 3) (h1 : e ≠ f) (h2 : g ≠ e) (h3 : g ≠ f) (h4 : e ≠ 2)
    (h5 : g ≠ 2) : f = 2 := by
  revert e f g; decide

lemma q0 (e f : Fin 3) : ∃ g, g ≠ e ∧ g ≠ f := by
  revert e f; decide

lemma q37 (e : Fin 3) : ({e} ∪ univ.erase e : Finset (Fin 3)) = univ := by
  revert e; decide

lemma q23 (U U' : Finset (Fin 3)) (h : 2 ≤ U.card) (h' : 2 ≤ U'.card) :
    (U ∩ U').Nonempty := by
  revert U U'; decide

lemma q38 (d d' : Fin 3) (h : d ≠ d') : (univ.erase d ∪ univ.erase d' : Finset (Fin 3)) = univ := by
  revert d d'; decide

lemma q36 (U s : Finset (Fin 3)) (hU : U.card = 2) (h : (s ∩ U).Nonempty) :
    (U \ s).card ≤ 1 := by
  revert U s; decide

lemma q4 (s : Finset (Fin 3)) (h : 2 ≤ s.card) : (univ \ s).card ≤ 1 := by
  revert s; decide

lemma q34 (c0 c1 c2 : Fin 3) (h0 : c0 ≠ 0) (h1 : c1 ≠ 1) (h2 : c2 ≠ 2) :
    ∃ d, ∀ i, i = d ∨ c0 = i ∨ c1 = i ∨ c2 = i := by
  revert c0 c1 c2; decide

variable {G a b c}

lemma q6 (hG : G.dominationNumber = 3) (u u' : α) :
    ∃ z, z ≠ u ∧ ¬ G.Adj z u ∧ z ≠ u' ∧ ¬ G.Adj z u' := by
  by_contra hcon
  push Not at hcon
  have hdom : G.IsDominating (({u, u'} : Finset α) : Set α) := by
    intro z
    by_cases h1 : z = u
    · exact .inl (by simp [h1])
    by_cases h2 : G.Adj z u
    · exact .inr ⟨u, by simp, h2⟩
    by_cases h3 : z = u'
    · exact .inl (by simp [h3])
    exact .inr ⟨u', by simp, hcon z h1 h2 h3⟩
  have h := dominationNumber_le_of_isDominating G _ hdom
  have := card_le_two (a := u) (b := u')
  omega

variable (hG : G.dominationNumber = 3)
  (hN : ∀ x, (x = a ∨ G.Adj x a ∨ x = b ∨ G.Adj x b) ↔ x ≠ c)
include hG hN

lemma q54 : c ≠ a ∧ c ≠ b ∧ ¬ G.Adj c a ∧ ¬ G.Adj c b := by
  have h := (hN c).not.2 (by simp)
  push Not at h
  exact ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩

lemma q55 : a ≠ b := by
  intro hab
  subst hab
  obtain ⟨z, h1, h2, h3, h4⟩ := q6 hG a c
  have := (hN z).2 h3
  tauto

lemma q15 (x : α) (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) : G.Adj x a ∨ G.Adj x b := by
  have := (hN x).2 hc
  tauto


lemma q20 : q59 G a b c a = {0} := by simp [q59]

lemma q18 : q59 G a b c b = {1} := by simp [q59, (q55 hG hN).symm]

lemma q21 : q59 G a b c c = {2} := by
  have h := q54 hG hN
  simp [q59, h.1, h.2.1]

lemma q16 (i : Fin 3) : q59 G a b c (q60 a b c i) = {i} := by
  fin_cases i
  · exact q20 hG hN
  · exact q18 hG hN
  · exact q21 hG hN

omit hG hN in
lemma q7 {x : α} (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) (i : Fin 3) :
    i ∈ q59 G a b c x ↔ G.Adj x (q60 a b c i) := by
  simp [q59, ha, hb, hc]

omit [Fintype α] [DecidableEq α] hG hN in
lemma q32 (x : α) : (∃ i, x = q60 a b c i) ∨ (x ≠ a ∧ x ≠ b ∧ x ≠ c) := by
  by_cases ha : x = a
  · exact .inl ⟨0, ha⟩
  by_cases hb : x = b
  · exact .inl ⟨1, hb⟩
  by_cases hc : x = c
  · exact .inl ⟨2, hc⟩
  exact .inr ⟨ha, hb, hc⟩

lemma q12 (x : α) : q59 G a b c x ≠ ∅ := by
  rcases q32 (a := a) (b := b) (c := c) x with ⟨i, rfl⟩ | ⟨ha, hb, hc⟩
  · rw [q16 hG hN]; simp
  · intro h
    rcases q15 hG hN x ha hb hc with h1 | h1
    · have : (0 : Fin 3) ∈ q59 G a b c x := (q7 ha hb hc 0).2 h1
      simp [h] at this
    · have : (1 : Fin 3) ∈ q59 G a b c x := (q7 ha hb hc 1).2 h1
      simp [h] at this

lemma q51 {x : α} (h : q59 G a b c x = {2}) : x = c := by
  rcases q32 (a := a) (b := b) (c := c) x with ⟨i, rfl⟩ | ⟨ha, hb, hc⟩
  · rw [q16 hG hN] at h
    rw [singleton_inj.1 h]; rfl
  · exfalso
    rcases q15 hG hN x ha hb hc with h1 | h1
    · have : (0 : Fin 3) ∈ q59 G a b c x := (q7 ha hb hc 0).2 h1
      simp [h] at this
    · have : (1 : Fin 3) ∈ q59 G a b c x := (q7 ha hb hc 1).2 h1
      simp [h] at this

lemma q56 {x : α} {i j : Fin 3} (h : q59 G a b c x = {i}) (hji : j ≠ i)
    (hadj : G.Adj x (q60 a b c j)) : x = q60 a b c i ∧ i ≠ 2 ∧ j ≠ 2 := by
  have hca := q54 hG hN
  rcases q32 (a := a) (b := b) (c := c) x with ⟨l, rfl⟩ | ⟨ha, hb, hc⟩
  · rw [q16 hG hN] at h
    obtain rfl := singleton_inj.1 h
    refine ⟨rfl, ?_, ?_⟩
    · rintro rfl
      fin_cases j <;> simp_all [q60, G.adj_comm]
    · rintro rfl
      fin_cases l <;> simp_all [q60, G.adj_comm]
  · have := (q7 ha hb hc j).2 hadj
    rw [h, mem_singleton] at this
    exact (hji this).elim

lemma q57 {i j : Fin 3} (hij : i ≠ j) (hadj : G.Adj (q60 a b c i) (q60 a b c j)) :
    ∃ u, u ≠ q60 a b c i ∧ q59 G a b c u = {i} := by
  obtain ⟨-, hi2, hj2⟩ := q56 hG hN (q16 hG hN i) hij.symm hadj
  have hca := q54 hG hN
  have hab := q55 hG hN
  have key : ∀ p q k : Fin 3, p ≠ q → p ≠ 2 → q ≠ 2 → G.Adj (q60 a b c p) (q60 a b c q) →
      k = 2 → ∃ u, u ≠ q60 a b c p ∧ q59 G a b c u = {p} := by
    intro p q k hpq hp hq hadj' hk
    obtain ⟨z, hz1, hz2, hz3, hz4⟩ := q6 hG (q60 a b c q) (q60 a b c 2)
    have hzp : z ≠ q60 a b c p := by
      rintro rfl
      exact hz2 hadj'
    have hzI : z ≠ a ∧ z ≠ b ∧ z ≠ c := by
      fin_cases p <;> fin_cases q <;> simp_all [q60]
    refine ⟨z, hzp, ?_⟩
    ext l
    rw [q7 hzI.1 hzI.2.1 hzI.2.2, mem_singleton]
    have hcov := q15 hG hN z hzI.1 hzI.2.1 hzI.2.2
    fin_cases p <;> fin_cases q <;> fin_cases l <;> simp_all [q60]
  exact key i j 2 hij hi2 hj2 hadj rfl

end

section
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {G : SimpleGraph α} {H : SimpleGraph β} {W : β → Finset α} {a b c : α}
  (hG : G.dominationNumber = 3)
  (hN : ∀ x, (x = a ∨ G.Adj x a ∨ x = b ∨ G.Adj x b) ↔ x ≠ c)
  (hdom : ∀ y x, x ∈ W y ∨ (∃ x' ∈ W y, G.Adj x x') ∨ ∃ y', H.Adj y y' ∧ x ∈ W y')

lemma q14 {i : Fin 3} {y : β} : i ∈ q64 G H W a b c y ↔
    ∀ y', (y' = y ∨ H.Adj y y') → ∀ x ∈ W y', q59 G a b c x ≠ {i} := by
  simp [q64]

lemma q48 {i : Fin 3} {y : β} {x : α} (hi : i ∈ q64 G H W a b c y) (hx : x ∈ W y) :
    q59 G a b c x ≠ {i} :=
  q14.1 hi y (.inl rfl) x hx

lemma q29 {i : Fin 3} {y y' : β} {x : α} (hi : i ∈ q64 G H W a b c y) (h : H.Adj y y')
    (hx : x ∈ W y') : q59 G a b c x ≠ {i} :=
  q14.1 hi y' (.inr h) x hx

lemma q26 {s : Finset (Fin 3)} {y : β} : s ∈ q61 G W a b c y ↔
    s.card = min (W y).card 3 ∧ ∀ x ∈ W y, (s ∩ q59 G a b c x).Nonempty := by
  simp [q61]

lemma q17 {s : Finset (Fin 3)} {y : β} : s ∈ q63 G H W a b c y ↔
    s ∈ q61 G W a b c y ∧ (q64 G H W a b c y = ∅ ∨ (s ∩ q64 G H W a b c y).Nonempty) := by
  rw [q63, mem_filter]

lemma q49 {y : β} : q58 G H W a b c y = 0 ↔ q25 G H W a b c y := by
  unfold q58; split_ifs with h1 h2 <;> simp_all

lemma q52 {y : β} : q58 G H W a b c y = 2 ↔ q39 G H W a b c y := by
  unfold q58; split_ifs with h1 h2 <;> simp_all [q39]

lemma q53 {y : β} : q58 G H W a b c y = 1 ↔
    ¬ q25 G H W a b c y ∧ ¬ q39 G H W a b c y := by
  unfold q58; split_ifs with h1 h2 <;> simp_all

include hdom in
lemma q46 {i : Fin 3} {y : β} {u : α} (hi : i ∈ q64 G H W a b c y)
    (hu : q59 G a b c u = {i}) : ∃ x ∈ W y, G.Adj u x := by
  rcases hdom y u with h | h | ⟨y', hy', h⟩
  · exact (q48 hi h hu).elim
  · exact h
  · exact (q29 hi hy' h hu).elim

include hdom in
lemma q43 {y : β} {z : α} (hz : ∀ x ∈ W y, z ≠ x ∧ ¬ G.Adj z x) :
    ∃ y', H.Adj y y' ∧ z ∈ W y' := by
  rcases hdom y z with h | ⟨x, hx, h⟩ | h
  · exact ((hz z h).1 rfl).elim
  · exact ((hz x hx).2 h).elim
  · exact h

omit [Fintype α] [DecidableEq α] in
lemma q3 (s : Finset α) (u0 : α) (h : s.card ≤ 2) :
    ∃ u u', ∀ x ∈ s, x = u ∨ x = u' := by
  classical
  rcases Nat.lt_or_ge s.card 2 with h1 | h1
  · rcases Nat.lt_or_ge s.card 1 with h0 | h0
    · refine ⟨u0, u0, fun x hx => ?_⟩
      have h0' : s.card = 0 := by omega
      rw [card_eq_zero.1 h0'] at hx
      simp at hx
    · obtain ⟨u, hu⟩ := card_eq_one.1 (by omega : s.card = 1)
      exact ⟨u, u, fun x hx => by rw [hu] at hx; exact .inl (mem_singleton.1 hx)⟩
  · obtain ⟨u, u', -, hu⟩ := card_eq_two.1 (by omega : s.card = 2)
    refine ⟨u, u', fun x hx => ?_⟩
    rw [hu] at hx
    simpa using hx

include hG hN hdom in
lemma q41 {y : β} (h : (W y).card ≤ 2) : ∃ y', H.Adj y y' ∧ (W y').Nonempty := by
  obtain ⟨u, u', hu⟩ := q3 (W y) a h
  obtain ⟨z, h1, h2, h3, h4⟩ := q6 hG u u'
  obtain ⟨y', hy', hz⟩ := q43 hdom (y := y) (z := z) fun x hx => by
    rcases hu x hx with rfl | rfl
    · exact ⟨h1, h2⟩
    · exact ⟨h3, h4⟩
  exact ⟨y', hy', z, hz⟩

include hG hN hdom in
lemma q30 {y : β} (k : Fin 3) (u : α) (hU : ∀ i, i ≠ k → i ∈ q64 G H W a b c y)
    (hW : ∀ x ∈ W y, x = u ∨ x = q60 a b c k) :
    ∃ y', H.Adj y y' ∧ ∃ z ∈ W y', q59 G a b c z = univ.erase k := by
  obtain ⟨z, h1, h2, h3, h4⟩ := q6 hG u (q60 a b c k)
  obtain ⟨y', hy', hz⟩ := q43 hdom (y := y) (z := z) fun x hx => by
    rcases hW x hx with rfl | rfl
    · exact ⟨h1, h2⟩
    · exact ⟨h3, h4⟩
  refine ⟨y', hy', z, hz, ?_⟩
  have hne : ∀ i, i ≠ k → q59 G a b c z ≠ {i} := fun i hi => q29 (hU i hi) hy' hz
  rcases q32 (a := a) (b := b) (c := c) z with ⟨l, rfl⟩ | ⟨ha, hb, hc⟩
  · have hlk : l ≠ k := fun e => h3 (e ▸ rfl)
    exact (hne l hlk (q16 hG hN l)).elim
  · refine q40 _ k (q12 hG hN z) ?_ hne
    rw [q7 ha hb hc]
    exact h4


include hG hN hdom in
lemma q9 {y : β} (hns : ¬ q25 G H W a b c y) :
    1 ≤ (W y).card ∧ (W y).card ≤ 2 := by
  by_contra hcon
  apply hns
  rcases Nat.lt_or_ge (W y).card 1 with h0 | h3
  · have hW : W y = ∅ := card_eq_zero.1 (by omega)
    have hU : q64 G H W a b c y = ∅ := by
      ext i
      simp only [Finset.notMem_empty, iff_false]
      intro hi
      obtain ⟨x, hx, -⟩ := q46 hdom hi (q16 hG hN i)
      simp [hW] at hx
    refine ⟨∅, q17.2 ⟨q26.2 ⟨by simp [hW], by simp [hW]⟩, .inl hU⟩, by simp [hU]⟩
  · have h3 : 3 ≤ (W y).card := by omega
    refine ⟨univ, q17.2 ⟨q26.2 ⟨by simp; omega, fun x _ => ?_⟩, ?_⟩, subset_univ _⟩
    · rw [univ_inter]
      exact nonempty_iff_ne_empty.2 (q12 hG hN x)
    · by_cases hU : q64 G H W a b c y = ∅
      · exact .inl hU
      · exact .inr (by rw [univ_inter]; exact nonempty_iff_ne_empty.2 hU)

include hG hN hdom in
lemma q42 {y : β} {x : α} (hns : ¬ q25 G H W a b c y) (hW : W y = {x}) :
    q64 G H W a b c y ⊆ q59 G a b c x ∧ 2 ≤ (q64 G H W a b c y).card ∧
      ∀ s, s ∈ q63 G H W a b c y ↔ ∃ e ∈ q64 G H W a b c y, s = {e} := by
  have hxW : x ∈ W y := by rw [hW]; exact mem_singleton_self x
  have hsub : q64 G H W a b c y ⊆ q59 G a b c x := by
    intro i hi
    obtain ⟨x', hx', hadj⟩ := q46 hdom hi (q16 hG hN i)
    rw [hW, mem_singleton] at hx'
    subst hx'
    have hne := q48 hi hxW
    rcases q32 (a := a) (b := b) (c := c) x' with ⟨j, rfl⟩ | ⟨ha, hb, hc⟩
    · have hji : j ≠ i := fun e => hne (e ▸ q16 hG hN j)
      obtain ⟨u, hu, hτu⟩ := q57 hG hN hji.symm hadj
      obtain ⟨x'', hx'', hadj2⟩ := q46 hdom hi hτu
      rw [hW, mem_singleton] at hx''
      subst hx''
      exact (hu (q56 hG hN hτu hji hadj2).1).elim
    · exact (q7 ha hb hc i).2 hadj.symm
  have hm : (W y).card = 1 := by rw [hW]; rfl
  have h2 : 2 ≤ (q64 G H W a b c y).card := by
    by_contra hlt
    apply hns
    rcases Nat.lt_or_ge (q64 G H W a b c y).card 1 with h0 | h1
    · have hU : q64 G H W a b c y = ∅ := card_eq_zero.1 (by omega)
      obtain ⟨e, he⟩ := nonempty_iff_ne_empty.2 (q12 hG hN x)
      refine ⟨{e}, q17.2 ⟨q26.2 ⟨by simp [hm], fun x' hx' => ?_⟩, .inl hU⟩,
        by simp [hU]⟩
      rw [hW, mem_singleton] at hx'
      subst hx'
      exact ⟨e, mem_inter.2 ⟨mem_singleton_self e, he⟩⟩
    · obtain ⟨i, hi⟩ := card_eq_one.1 (by omega : (q64 G H W a b c y).card = 1)
      have hix : i ∈ q59 G a b c x := hsub (by rw [hi]; exact mem_singleton_self i)
      refine ⟨{i}, q17.2 ⟨q26.2 ⟨by simp [hm], fun x' hx' => ?_⟩, .inr ?_⟩,
        by rw [hi]⟩
      · rw [hW, mem_singleton] at hx'
        subst hx'
        exact ⟨i, mem_inter.2 ⟨mem_singleton_self i, hix⟩⟩
      · rw [hi]; simp
  refine ⟨hsub, h2, fun s => ⟨fun hs => ?_, ?_⟩⟩
  · obtain ⟨hA, hL⟩ := q17.1 hs
    obtain ⟨hc, -⟩ := q26.1 hA
    rw [hm] at hc
    obtain ⟨e, rfl⟩ := card_eq_one.1 hc
    rcases hL with hU | ⟨i, hi⟩
    · rw [hU] at h2; simp at h2
    · rw [mem_inter, mem_singleton] at hi
      obtain ⟨rfl, hi⟩ := hi
      exact ⟨i, hi, rfl⟩
  · rintro ⟨e, he, rfl⟩
    refine q17.2 ⟨q26.2 ⟨by simp [hm], fun x' hx' => ?_⟩, .inr ⟨e, by simp [he]⟩⟩
    rw [hW, mem_singleton] at hx'
    subst hx'
    exact ⟨e, mem_inter.2 ⟨mem_singleton_self e, hsub he⟩⟩

include hG hN hdom in
lemma q31 {y : β} {p q : α} {e f g : Fin 3} (hW : W y = {p, q})
    (hp : q59 G a b c p = {e}) (hq : q59 G a b c q = {f}) (hef : e ≠ f) (hge : g ≠ e)
    (hgf : g ≠ f) (hg : g ∈ q64 G H W a b c y) (hadj : G.Adj (q60 a b c g) p) : False := by
  obtain ⟨rfl, he2, hg2⟩ := q56 hG hN hp hge hadj.symm
  have hf2 : f = 2 := q28 e f g hef hge hgf he2 hg2
  subst hf2
  have hqc : q = q60 a b c 2 := q51 hG hN hq
  obtain ⟨u, hu, hτu⟩ := q57 hG hN hge hadj
  obtain ⟨x, hx, hux⟩ := q46 hdom hg hτu
  rw [hW, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact hu (q56 hG hN hτu hge.symm hux).1
  · rw [hqc] at hux
    exact hu (q56 hG hN hτu hgf.symm hux).1

include hG hN hdom in
lemma q44 {y : β} (hns : ¬ q25 G H W a b c y) (hm : (W y).card = 2) :
    2 ≤ (q64 G H W a b c y).card ∧
      (∀ i, i ∉ q64 G H W a b c y → ∃ p ∈ W y, q59 G a b c p = {i}) ∧
      ∀ s, s ∈ q63 G H W a b c y ↔ ∃ d ∈ q64 G H W a b c y, s = univ.erase d := by
  obtain ⟨p, q, hpq, hW⟩ := card_eq_two.1 hm
  have hpW : p ∈ W y := by rw [hW]; simp
  have hqW : q ∈ W y := by rw [hW]; simp
  have hA : ∀ d, d ∈ q64 G H W a b c y → univ.erase d ∈ q61 G W a b c y := by
    intro d hd
    refine q26.2 ⟨by rw [hm, q2]; rfl, fun x hx => ?_⟩
    exact q35 _ d (q12 hG hN x) (q48 hd hx)
  have hP : ∀ d, d ∈ q64 G H W a b c y ∨ q59 G a b c p = {d} ∨ q59 G a b c q = {d} := by
    intro d
    by_contra hcon
    push Not at hcon
    obtain ⟨hdU, hdp, hdq⟩ := hcon
    apply hns
    have hsub : q64 G H W a b c y ⊆ univ.erase d := fun i hi =>
      mem_erase.2 ⟨fun e => hdU (e ▸ hi), mem_univ i⟩
    refine ⟨univ.erase d, q17.2 ⟨q26.2 ⟨by rw [hm, q2]; rfl,
      fun x hx => ?_⟩, ?_⟩, hsub⟩
    · rw [hW, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact q35 _ d (q12 hG hN x) hdp
      · exact q35 _ d (q12 hG hN x) hdq
    · by_cases hU : q64 G H W a b c y = ∅
      · exact .inl hU
      · obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hU
        exact .inr ⟨i, mem_inter.2 ⟨hsub hi, hi⟩⟩
  have h2 : 2 ≤ (q64 G H W a b c y).card := by
    by_contra hlt
    obtain ⟨d1, d2, h12, h1, h2⟩ := q47 (q64 G H W a b c y) (by omega)
    have key : ∀ (p q : α) (e f : Fin 3), W y = {p, q} → q59 G a b c p = {e} →
        q59 G a b c q = {f} → e ≠ f → (∀ d, d ∈ q64 G H W a b c y ∨ q59 G a b c p = {d} ∨
          q59 G a b c q = {d}) → False := by
      intro p q e f hW' hp hq hef hP'
      obtain ⟨g, hge, hgf⟩ := q0 e f
      have hg : g ∈ q64 G H W a b c y := by
        rcases hP' g with h | h | h
        · exact h
        · exact (hge (singleton_inj.1 (h.symm.trans hp))).elim
        · exact (hgf (singleton_inj.1 (h.symm.trans hq))).elim
      obtain ⟨x, hx, hadj⟩ := q46 hdom hg (q16 hG hN g)
      rw [hW', mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact q31 hG hN hdom hW' hp hq hef hge hgf hg hadj
      · rw [pair_comm] at hW'
        exact q31 hG hN hdom hW' hq hp hef.symm hgf hge hg hadj
    rcases hP d1 with h | hp1 | hq1
    · exact h1 h
    · rcases hP d2 with h | hp2 | hq2
      · exact h2 h
      · exact h12 (singleton_inj.1 (hp1.symm.trans hp2))
      · exact key p q d1 d2 hW hp1 hq2 h12 hP
    · rcases hP d2 with h | hp2 | hq2
      · exact h2 h
      · exact key p q d2 d1 hW hp2 hq1 h12.symm hP
      · exact h12 (singleton_inj.1 (hq1.symm.trans hq2))
  refine ⟨h2, fun i hi => ?_, fun s => ⟨fun hs => ?_, ?_⟩⟩
  · rcases hP i with h | h | h
    · exact (hi h).elim
    · exact ⟨p, hpW, h⟩
    · exact ⟨q, hqW, h⟩
  · obtain ⟨hAs, -⟩ := q17.1 hs
    obtain ⟨hc, hmeet⟩ := q26.1 hAs
    rw [hm] at hc
    obtain ⟨d, rfl⟩ := q22 s hc
    refine ⟨d, ?_, rfl⟩
    rcases hP d with h | h | h
    · exact h
    · have := hmeet p hpW
      rw [h] at this
      simp at this
    · have := hmeet q hqW
      rw [h] at this
      simp at this
  · rintro ⟨d, hd, rfl⟩
    exact q17.2 ⟨hA d hd, .inr (q27 _ d h2)⟩


include hG hN hdom in
lemma q50 {y : β} (hns : ¬ q25 G H W a b c y) :
    2 ≤ (q64 G H W a b c y).card ∧
      (((W y).card = 1 ∧ ∀ s, s ∈ q63 G H W a b c y ↔ ∃ e ∈ q64 G H W a b c y, s = {e}) ∨
       ((W y).card = 2 ∧ ∀ s, s ∈ q63 G H W a b c y ↔
          ∃ d ∈ q64 G H W a b c y, s = univ.erase d)) := by
  obtain ⟨h1, h2⟩ := q9 hG hN hdom hns
  rcases Nat.lt_or_ge (W y).card 2 with hm | hm
  · obtain ⟨x, hx⟩ := card_eq_one.1 (by omega : (W y).card = 1)
    obtain ⟨-, hU, hL⟩ := q42 hG hN hdom hns hx
    exact ⟨hU, .inl ⟨by omega, hL⟩⟩
  · obtain ⟨hU, -, hL⟩ := q44 hG hN hdom hns (by omega)
    exact ⟨hU, .inr ⟨by omega, hL⟩⟩

include hG hN hdom in
lemma q33 {y y' : β} (hy : ¬ q25 G H W a b c y) (hy' : ¬ q25 G H W a b c y')
    (h : ¬ ((W y).card = 1 ∧ (W y').card = 1)) :
    ∃ s ∈ q63 G H W a b c y, ∃ s' ∈ q63 G H W a b c y',
      q64 G H W a b c y ∪ q64 G H W a b c y' ⊆ s ∪ s' := by
  obtain ⟨hU, hc⟩ := q50 hG hN hdom hy
  obtain ⟨hU', hc'⟩ := q50 hG hN hdom hy'
  rcases hc with ⟨hm, hL⟩ | ⟨hm, hL⟩ <;> rcases hc' with ⟨hm', hL'⟩ | ⟨hm', hL'⟩
  · exact (h ⟨hm, hm'⟩).elim
  · obtain ⟨e, he⟩ := q23 _ _ hU hU'
    rw [mem_inter] at he
    refine ⟨{e}, (hL _).2 ⟨e, he.1, rfl⟩, univ.erase e, (hL' _).2 ⟨e, he.2, rfl⟩, ?_⟩
    rw [q37 e]; exact subset_univ _
  · obtain ⟨e, he⟩ := q23 _ _ hU hU'
    rw [mem_inter] at he
    refine ⟨univ.erase e, (hL _).2 ⟨e, he.1, rfl⟩, {e}, (hL' _).2 ⟨e, he.2, rfl⟩, ?_⟩
    rw [union_comm (univ.erase e), q37 e]; exact subset_univ _
  · obtain ⟨d, hd⟩ := card_pos.1 (by omega : 0 < (q64 G H W a b c y).card)
    obtain ⟨d', hd', hdd⟩ := exists_mem_ne (by omega : 1 < (q64 G H W a b c y').card) d
    refine ⟨univ.erase d, (hL _).2 ⟨d, hd, rfl⟩, univ.erase d', (hL' _).2 ⟨d', hd', rfl⟩, ?_⟩
    rw [q38 d d' hdd.symm]; exact subset_univ _

include hG hN hdom in
lemma q11 {y y' : β} (hy : ¬ q25 G H W a b c y) (hy' : ¬ q25 G H W a b c y')
    (hm : (W y).card = 1) (hm' : (W y').card = 1)
    (hUU : q64 G H W a b c y' = q64 G H W a b c y) (h2 : (q64 G H W a b c y).card = 2) :
    ∃ s ∈ q63 G H W a b c y, ∃ s' ∈ q63 G H W a b c y',
      q64 G H W a b c y ∪ q64 G H W a b c y' ⊆ s ∪ s' := by
  obtain ⟨-, hc⟩ := q50 hG hN hdom hy
  obtain ⟨-, hc'⟩ := q50 hG hN hdom hy'
  obtain ⟨-, hL⟩ := hc.resolve_right (fun h => by omega)
  obtain ⟨-, hL'⟩ := hc'.resolve_right (fun h => by omega)
  obtain ⟨e, f, hef, hU⟩ := card_eq_two.1 h2
  refine ⟨{e}, (hL _).2 ⟨e, by simp [hU], rfl⟩, {f}, (hL' _).2 ⟨f, by simp [hUU, hU], rfl⟩, ?_⟩
  rw [hUU, union_self, hU]
  intro i hi
  simp at hi
  simp [hi]

include hG hN hdom in
lemma q10 {y y' : β} (hy : ¬ q25 G H W a b c y) (hm : (W y).card = 1)
    (h : ∀ s' ∈ q63 G H W a b c y', (q64 G H W a b c y \ s').card ≤ 1) :
    ∀ s' ∈ q63 G H W a b c y', ∃ s ∈ q63 G H W a b c y, q64 G H W a b c y ⊆ s ∪ s' := by
  intro s' hs'
  obtain ⟨hU, hc⟩ := q50 hG hN hdom hy
  obtain ⟨-, hL⟩ := hc.resolve_right (fun h => by omega)
  obtain ⟨e, he, hall⟩ : ∃ e ∈ q64 G H W a b c y,
      ∀ i ∈ q64 G H W a b c y, i ∉ s' → i = e := by
    by_cases hne : (q64 G H W a b c y \ s').Nonempty
    · obtain ⟨e, he⟩ := hne
      refine ⟨e, (mem_sdiff.1 he).1, fun i hi his => ?_⟩
      exact card_le_one.1 (h s' hs') i (mem_sdiff.2 ⟨hi, his⟩) e he
    · obtain ⟨e, he⟩ := card_pos.1 (by omega : 0 < (q64 G H W a b c y).card)
      refine ⟨e, he, fun i hi his => (hne ⟨i, mem_sdiff.2 ⟨hi, his⟩⟩).elim⟩
  refine ⟨{e}, (hL _).2 ⟨e, he, rfl⟩, fun i hi => ?_⟩
  by_cases his : i ∈ s'
  · exact mem_union_right _ his
  · rw [hall i hi his]; exact mem_union_left _ (mem_singleton_self e)

include hG hN hdom in
lemma q13 {y y' : β} (hy : ¬ q25 G H W a b c y) (hm : (W y).card = 2)
    (h : ∀ s' ∈ q63 G H W a b c y', (s' ∩ q64 G H W a b c y).Nonempty) :
    ∀ s' ∈ q63 G H W a b c y', ∃ s ∈ q63 G H W a b c y, q64 G H W a b c y ⊆ s ∪ s' := by
  intro s' hs'
  obtain ⟨hU, hc⟩ := q50 hG hN hdom hy
  obtain ⟨-, hL⟩ := hc.resolve_left (fun h => by omega)
  obtain ⟨d, hd⟩ := h s' hs'
  rw [mem_inter] at hd
  refine ⟨univ.erase d, (hL _).2 ⟨d, hd.2, rfl⟩, fun i hi => ?_⟩
  by_cases hid : i = d
  · rw [hid]; exact mem_union_right _ hd.1
  · exact mem_union_left _ (mem_erase.2 ⟨hid, mem_univ i⟩)

lemma q19 {y y' : β} (hy : ¬ q25 G H W a b c y) (hadj : H.Adj y y')
    (hl : q39 G H W a b c y') :
    (W y').card = 1 ∧ q64 G H W a b c y' = univ ∧ (W y).card ≤ 1 := by
  rcases hl.2 with ⟨h1, h2, h3⟩ | ⟨-, -, -, h4⟩
  · exact ⟨h1, h2, h3 y hadj.symm⟩
  · exact (hy (h4 y hadj.symm)).elim

include hG hN hdom in
lemma q5 {y : β} (hl : q39 G H W a b c y) (j : Fin 3) : q60 a b c j ∉ W y := by
  intro hj
  rcases hl.2 with ⟨h1, h2, -⟩ | ⟨-, h4, -, -⟩
  · obtain ⟨x, hx⟩ := card_eq_one.1 h1
    obtain ⟨hsub, -, -⟩ := q42 hG hN hdom hl.1 hx
    rw [hx, mem_singleton] at hj
    rw [h2, ← hj, q16 hG hN] at hsub
    have := card_le_card hsub
    simp at this
  · have := h4 _ hj
    fin_cases j <;> simp_all [q60]

include hG hN hdom in
lemma q24 {y : β} {z : α} (hns : ¬ q25 G H W a b c y) (hm : (W y).card = 1)
    (hz : z ∈ W y) : W y = {z} ∧ q64 G H W a b c y ⊆ q59 G a b c z := by
  obtain ⟨x, hx⟩ := card_eq_one.1 hm
  have : z = x := by rw [hx] at hz; exact mem_singleton.1 hz
  subst this
  exact ⟨hx, (q42 hG hN hdom hns hx).1⟩

include hG hN hdom in
lemma q1 {y : β} (hns : ¬ q25 G H W a b c y) (hnl : ¬ q39 G H W a b c y) :
    ∃ y', q45 G H W a b c y y' := by
  obtain ⟨hU2, hc⟩ := q50 hG hN hdom hns
  have hU3 : (q64 G H W a b c y).card ≤ 3 := by
    simpa using card_le_univ (q64 G H W a b c y)
  have hk2 : ∀ y', ¬ q39 G H W a b c y' → q58 G H W a b c y' ≠ 2 :=
    fun y' h e => h (q52.1 e)
  have hk1 : ∀ y', q58 G H W a b c y' = 1 → ¬ q25 G H W a b c y' :=
    fun y' h => (q53.1 h).1
  rcases hc with ⟨hm, hL⟩ | ⟨hm, hL⟩
  · obtain ⟨x, hx⟩ := card_eq_one.1 hm
    rcases Nat.lt_or_ge (q64 G H W a b c y).card 3 with h2 | h3
    · obtain ⟨k, hk⟩ := q22 (q64 G H W a b c y) (by omega)
      obtain ⟨y', hadj, z, hz, hτz⟩ := q30 hG hN hdom k x
        (fun i hi => by rw [hk]; exact mem_erase.2 ⟨hi, mem_univ i⟩)
        (fun x' hx' => by rw [hx] at hx'; exact .inl (mem_singleton.1 hx'))
      rw [← hk] at hτz
      have hsame : ¬ q25 G H W a b c y' → (W y').card = 1 →
          q64 G H W a b c y' = q64 G H W a b c y := by
        intro hns' hm'
        have hsub := (q24 hG hN hdom hns' hm' hz).2
        rw [hτz] at hsub
        have h5 := (q50 hG hN hdom hns').1
        have h6 : (q64 G H W a b c y).card ≤ (q64 G H W a b c y').card := by omega
        exact eq_of_subset_of_card_le hsub h6
      refine ⟨y', hadj, hk2 y' fun hl => ?_, q10 hG hN hdom hns hm fun s' hs' => ?_,
        fun h1 => ?_⟩
      · obtain ⟨h1, h2', -⟩ := q19 hns hadj hl
        have := hsame hl.1 h1
        rw [h2'] at this
        rw [← this] at h2
        simp at h2
      · obtain ⟨-, hmeet⟩ := q26.1 (q17.1 hs').1
        have := hmeet z hz
        rw [hτz] at this
        exact q36 _ _ (by omega) this
      · by_cases hm' : (W y').card = 1
        · exact q11 hG hN hdom hns (hk1 y' h1) hm hm' (hsame (hk1 y' h1) hm') (by omega)
        · exact q33 hG hN hdom hns (hk1 y' h1) fun h => hm' h.2
    · have hUu : q64 G H W a b c y = univ := eq_univ_of_card _ (by simp; omega)
      obtain ⟨y', hadj, hbig⟩ : ∃ y', H.Adj y y' ∧ 1 < (W y').card := by
        by_contra hcon
        push Not at hcon
        exact hnl ⟨hns, .inl ⟨hm, hUu, hcon⟩⟩
      refine ⟨y', hadj, hk2 y' fun hl => ?_, q10 hG hN hdom hns hm fun s' hs' => ?_,
        fun h1 => q33 hG hN hdom hns (hk1 y' h1) fun h => by omega⟩
      · have := (q19 hns hadj hl).1; omega
      · obtain ⟨hcard, -⟩ := q26.1 (q17.1 hs').1
        rw [hUu]
        exact q4 _ (by omega)
  · rcases Nat.lt_or_ge (q64 G H W a b c y).card 3 with h2 | h3
    · obtain ⟨i, hi⟩ := q22 (q64 G H W a b c y) (by omega)
      have hiU : i ∉ q64 G H W a b c y := by rw [hi]; simp
      by_cases hI : ∃ j, q60 a b c j ∈ W y
      · obtain ⟨j, hj⟩ := hI
        have hji : j = i := by
          by_contra hne
          have hjU : j ∈ q64 G H W a b c y := by rw [hi]; exact mem_erase.2 ⟨hne, mem_univ j⟩
          exact q48 hjU hj (q16 hG hN j)
        subst hji
        obtain ⟨p, q, hpq, hW⟩ := card_eq_two.1 hm
        obtain ⟨u, hu⟩ : ∃ u, ∀ x ∈ W y, x = u ∨ x = q60 a b c j := by
          rw [hW, mem_insert, mem_singleton] at hj
          rcases hj with hj | hj
          · exact ⟨q, fun x hx => by
              rw [hW, mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact .inr hj.symm
              · exact .inl rfl⟩
          · exact ⟨p, fun x hx => by
              rw [hW, mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact .inl rfl
              · exact .inr hj.symm⟩
        obtain ⟨y', hadj, z, hz, hτz⟩ := q30 hG hN hdom j u
          (fun l hl => by rw [hi]; exact mem_erase.2 ⟨hl, mem_univ l⟩) hu
        rw [← hi] at hτz
        refine ⟨y', hadj, hk2 y' fun hl => ?_, q13 hG hN hdom hns hm fun s' hs' => ?_,
          fun h1 => q33 hG hN hdom hns (hk1 y' h1) fun h => by omega⟩
        · have := (q19 hns hadj hl).2.2; omega
        · obtain ⟨-, hmeet⟩ := q26.1 (q17.1 hs').1
          have := hmeet z hz
          rwa [hτz] at this
      · push Not at hI
        obtain ⟨y', hadj, hns'⟩ : ∃ y', H.Adj y y' ∧ ¬ q25 G H W a b c y' := by
          by_contra hcon
          push Not at hcon
          refine hnl ⟨hns, .inr ⟨hm, fun x hx => ⟨?_, ?_, ?_⟩, by omega, hcon⟩⟩
          · rintro rfl; exact hI 0 hx
          · rintro rfl; exact hI 1 hx
          · rintro rfl; exact hI 2 hx
        obtain ⟨p, hp, hτp⟩ := (q44 hG hN hdom hns hm).2.1 i hiU
        have hiU' : i ∉ q64 G H W a b c y' := fun h =>
          q14.1 h y (.inr hadj.symm) p hp hτp
        have hsub : q64 G H W a b c y' ⊆ q64 G H W a b c y := fun e he => by
          rw [hi]
          exact mem_erase.2 ⟨fun h => hiU' (h ▸ he), mem_univ e⟩
        obtain ⟨hU2', hc'⟩ := q50 hG hN hdom hns'
        have h6 : (q64 G H W a b c y).card ≤ (q64 G H W a b c y').card := by omega
        have hUU : q64 G H W a b c y' = q64 G H W a b c y := eq_of_subset_of_card_le hsub h6
        refine ⟨y', hadj, hk2 y' fun hl => ?_, q13 hG hN hdom hns hm fun s' hs' => ?_,
          fun h1 => q33 hG hN hdom hns (hk1 y' h1) fun h => by omega⟩
        · have := (q19 hns hadj hl).2.2; omega
        · rcases hc' with ⟨-, hL'⟩ | ⟨-, hL'⟩
          · obtain ⟨e, he, rfl⟩ := (hL' s').1 hs'
            exact ⟨e, mem_inter.2 ⟨mem_singleton_self e, hUU ▸ he⟩⟩
          · obtain ⟨d, -, rfl⟩ := (hL' s').1 hs'
            exact q27 _ d (by omega)
    · have hUu : q64 G H W a b c y = univ := eq_univ_of_card _ (by simp; omega)
      obtain ⟨y', hadj, hne⟩ := q41 hG hN hdom (y := y) (by omega)
      refine ⟨y', hadj, hk2 y' fun hl => ?_, q13 hG hN hdom hns hm fun s' hs' => ?_,
        fun h1 => q33 hG hN hdom hns (hk1 y' h1) fun h => by omega⟩
      · have := (q19 hns hadj hl).2.2; omega
      · obtain ⟨hcard, -⟩ := q26.1 (q17.1 hs').1
        have : 0 < s'.card := by
          rw [hcard]
          have := card_pos.2 hne
          omega
        rw [hUu, inter_univ]
        exact card_pos.1 this


include hG hN hdom in
lemma q8 {y : β} (hl : q39 G H W a b c y) (C : β → Finset (Fin 3))
    (hC : ∀ y', q58 G H W a b c y' ≠ 2 → C y' ∈ q63 G H W a b c y') :
    ∃ s : Finset (Fin 3), s.card ≤ (W y).card ∧
      (∀ i, i ∈ s ∨ ∃ y', H.Adj y y' ∧ q58 G H W a b c y' ≠ 2 ∧ i ∈ C y') ∧
      (s ∈ q63 G H W a b c y ∨ ∀ y', H.Adj y y' → ∀ i,
        i ∈ s ∨ i ∈ C y' ∨ ∃ y'', H.Adj y' y'' ∧ q58 G H W a b c y'' ≠ 2 ∧ i ∈ C y'') := by
  have hns := hl.1
  have hk2 : ∀ y', ¬ q39 G H W a b c y' → q58 G H W a b c y' ≠ 2 :=
    fun y' h e => h (q52.1 e)
  rcases hl.2 with ⟨hm, hUu, hnb⟩ | ⟨hm, -, hU2, hall⟩
  · obtain ⟨x, hx⟩ := card_eq_one.1 hm
    have hxW : x ∈ W y := by rw [hx]; exact mem_singleton_self x
    have hye : ∀ e : Fin 3, ∃ y', H.Adj y y' ∧ q58 G H W a b c y' ≠ 2 ∧
        ∃ c', C y' = {c'} ∧ c' ≠ e := by
      intro e
      obtain ⟨y', hadj, z, hz, hτz⟩ := q30 hG hN hdom e x
        (fun i _ => by rw [hUu]; exact mem_univ i)
        (fun x' hx' => by rw [hx] at hx'; exact .inl (mem_singleton.1 hx'))
      have hm' : (W y').card = 1 := le_antisymm (hnb y' hadj) (card_pos.2 ⟨z, hz⟩)
      have hk : q58 G H W a b c y' ≠ 2 := hk2 y' fun hl' => by
        have h1 := (q19 hns hadj hl').2.1
        have h2 := (q24 hG hN hdom hl'.1 hm' hz).2
        rw [h1, hτz] at h2
        have := card_le_card h2
        rw [q2] at this
        simp at this
      obtain ⟨hcard, hmeet⟩ := q26.1 (q17.1 (hC y' hk)).1
      rw [hm'] at hcard
      obtain ⟨c', hc'⟩ := card_eq_one.1 hcard
      refine ⟨y', hadj, hk, c', hc', fun hce => ?_⟩
      have := hmeet z hz
      rw [hc', hτz, hce] at this
      simp at this
    choose yy hadj hk cc hcc hne using hye
    obtain ⟨d, hd⟩ := q34 (cc 0) (cc 1) (cc 2) (hne 0) (hne 1) (hne 2)
    refine ⟨{d}, by rw [hm]; simp, fun i => ?_, .inl ?_⟩
    · have hcov : ∀ e, cc e = i → ∃ y', H.Adj y y' ∧ q58 G H W a b c y' ≠ 2 ∧ i ∈ C y' :=
        fun e he => ⟨yy e, hadj e, hk e, by rw [hcc e, he]; exact mem_singleton_self i⟩
      rcases hd i with h | h | h | h
      · exact .inl (by rw [h]; exact mem_singleton_self d)
      · exact .inr (hcov 0 h)
      · exact .inr (hcov 1 h)
      · exact .inr (hcov 2 h)
    · obtain ⟨-, -, hL⟩ := q42 hG hN hdom hns hx
      exact (hL _).2 ⟨d, by rw [hUu]; exact mem_univ d, rfl⟩
  · obtain ⟨i, hi⟩ := q22 (q64 G H W a b c y) hU2
    have hL := ((q44 hG hN hdom hns hm).2.2)
    have hstat : ∀ y', H.Adj y y' → q58 G H W a b c y' ≠ 2 := fun y' hadj e => by
      have := q49.2 (hall y' hadj)
      rw [this] at e
      exact absurd e (by decide)
    by_cases hα : ∃ y', H.Adj y y' ∧ ∃ d ∈ C y', d ≠ i
    · obtain ⟨y', hadj, d, hd, hdi⟩ := hα
      refine ⟨univ.erase d, by rw [hm, q2], fun j => ?_, .inl ?_⟩
      · by_cases hjd : j = d
        · exact .inr ⟨y', hadj, hstat y' hadj, hjd ▸ hd⟩
        · exact .inl (mem_erase.2 ⟨hjd, mem_univ j⟩)
      · exact (hL _).2 ⟨d, by rw [hi]; exact mem_erase.2 ⟨hdi, mem_univ d⟩, rfl⟩
    · push Not at hα
      refine ⟨univ.erase i, by rw [hm, q2], fun j => ?_, .inr fun y' hadj j => ?_⟩
      · by_cases hji : j = i
        · subst hji
          obtain ⟨y', hadj, hne⟩ := q41 hG hN hdom (y := y) (by omega)
          obtain ⟨hcard, -⟩ := q26.1 (q17.1 (hC y' (hstat y' hadj))).1
          have : 0 < (C y').card := by
            rw [hcard]
            have := card_pos.2 hne
            omega
          obtain ⟨d, hd⟩ := card_pos.1 this
          exact .inr ⟨y', hadj, hstat y' hadj, hα y' hadj d hd ▸ hd⟩
        · exact .inl (mem_erase.2 ⟨hji, mem_univ j⟩)
      · by_cases hji : j = i
        · subst hji
          by_cases hne : (C y').Nonempty
          · obtain ⟨d, hd⟩ := hne
            exact .inr (.inl (hα y' hadj d hd ▸ hd))
          · rw [not_nonempty_iff_eq_empty] at hne
            obtain ⟨hcard, -⟩ := q26.1 (q17.1 (hC y' (hstat y' hadj))).1
            rw [hne, card_empty] at hcard
            have hW0 : W y' = ∅ := card_eq_zero.1 (by omega)
            rcases hdom y' (q60 a b c j) with h | ⟨x', hx', -⟩ | ⟨y'', hadj'', h⟩
            · rw [hW0] at h; simp at h
            · rw [hW0] at hx'; simp at hx'
            · have hk'' : q58 G H W a b c y'' ≠ 2 := hk2 y'' fun hl'' =>
                q5 hG hN hdom hl'' j h
              obtain ⟨-, hmeet⟩ := q26.1 (q17.1 (hC y'' hk'')).1
              have := hmeet _ h
              rw [q16 hG hN] at this
              obtain ⟨d, hd⟩ := this
              rw [mem_inter, mem_singleton] at hd
              exact .inr (.inr ⟨y'', hadj'', hk'', hd.2 ▸ hd.1⟩)
        · exact .inl (mem_erase.2 ⟨hji, mem_univ j⟩)

end

theorem vz_lemC : OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R1_H2_R1_H2_R1.H2:= by
  intro α β _ _ _ _ G H W hG ⟨a, b, c, hN⟩ hdom
  refine ⟨q63 G H W a b c, q64 G H W a b c, q58 G H W a b c, q62 G H W a b c,
    fun y s hs => ?_, fun y i hi => ?_, fun y hy => q49.1 hy, fun y hy => ?_,
    fun y hy C hC => q8 hG hN hdom (q52.1 hy) C hC⟩
  · obtain ⟨hc, -⟩ := q26.1 (q17.1 hs).1
    rw [hc]
    exact min_le_left _ _
  · rw [q14] at hi
    push Not at hi
    obtain ⟨y', hy', x, hx, hτ⟩ := hi
    refine ⟨y', hy', fun s hs => ?_⟩
    obtain ⟨-, hmeet⟩ := q26.1 (q17.1 hs).1
    obtain ⟨d, hd⟩ := hmeet x hx
    rw [hτ, mem_inter, mem_singleton] at hd
    exact hd.2 ▸ hd.1
  · obtain ⟨hns, hnl⟩ := q53.1 hy
    have hex := q1 hG hN hdom hns hnl
    have hw : q62 G H W a b c y = hex.choose := by simp [q62, hex]
    rw [hw]
    exact hex.choose_spec

end OMA

theorem OMA.solution : OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 :=
  OMA.vz_lemC
