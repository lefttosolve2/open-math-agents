import OMAReductions.R_opg_seymours_self_minor_conjecture_R6


namespace SeymourFinite
open Function SimpleGraph

def coneAdj {V : Type*} (G : SimpleGraph V) : Option V → Option V → Prop
  | none, none => False
  | some x, some y => G.Adj x y
  | _, _ => True

def coneGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj := coneAdj G
  symm := ⟨by intro u v h; cases u <;> cases v <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun u => by cases u with | none => exact id | some x => exact G.loopless.irrefl x⟩

end SeymourFinite



namespace SeymourFinite

open Function OMA.S_opg_seymours_self_minor_conjecture

variable {V : Type*} {G : SimpleGraph V}

private theorem Rigidity.singleton_of_not_proper {B : V → Set V}
    (hB : IsSelfMinorModel G B) (hp : ¬ IsProperModel G B) :
    ∃ k : V → V, Surjective k ∧ (∀ u, B u = {k u}) ∧
      ∀ u v, G.Adj (k u) (k v) → G.Adj u v := by
  classical
  have nonemptyBranch (u : V) : ∃ x, x ∈ B u := by
    obtain ⟨x⟩ := (hB.1 u).nonempty
    exact ⟨x, x.property⟩
  choose k hk using nonemptyBranch
  have singleton (u : V) : B u = {k u} := by
    ext x
    constructor
    · intro hx
      apply Set.mem_singleton_iff.mpr
      by_contra hne
      exact hp (.inr (.inl ⟨u, x, hx, k u, hk u, hne⟩))
    · intro hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact hk u
  refine ⟨k, ?_, singleton, ?_⟩
  · intro x
    by_contra hx
    apply hp
    left
    refine ⟨x, fun u hu => hx ⟨u, ?_⟩⟩
    rw [singleton, Set.mem_singleton_iff] at hu
    exact hu.symm
  · intro u v huv
    by_contra hno
    have hne : u ≠ v := fun h => huv.ne (congrArg k h)
    exact hp (.inr (.inr ⟨u, v, k u, k v, hne, hno, hk u, hk v, huv⟩))

-- This is the restriction in `minor_of_cone_minor`, with its branch sets explicit.
private theorem Rigidity.restrict_model {B : Option V → Set (Option V)}
    (hB : IsSelfMinorModel (coneGraph G) B) (f : V → Option V) (hf : Injective f)
    (hmap : ∀ u v, G.Adj u v → (coneGraph G).Adj (f u) (f v))
    (hsafe : ∀ u, none ∉ B (f u)) :
    IsSelfMinorModel G (fun u => some ⁻¹' B (f u)) := by
  classical
  have strip {u : V} {z : Option V} (hz : z ∈ B (f u)) : ∃ x, some x = z :=
    Option.ne_none_iff_exists.mp fun e => hsafe u (e ▸ hz)
  refine ⟨?_, fun _ _ huv => (hB.2.1 (hf.ne huv)).preimage _, ?_⟩
  · intro u
    let g (z : B (f u)) : (some ⁻¹' B (f u) : Set V) :=
      ⟨(strip z.property).choose, by
        change some (strip z.property).choose ∈ B (f u)
        rw [(strip z.property).choose_spec]
        exact z.property⟩
    have hg (z : B (f u)) : some (g z).val = z.val := (strip z.property).choose_spec
    let φ : (coneGraph G).induce (B (f u)) →g G.induce (some ⁻¹' B (f u)) :=
      ⟨g, fun {x y} hxy => by
        change (coneGraph G).Adj (some (g x).val) (some (g y).val)
        rwa [hg, hg]⟩
    apply (hB.1 _).map φ
    intro z
    exact ⟨⟨some z.val, z.property⟩, Subtype.ext (Option.some.inj (hg _))⟩
  · intro u v huv
    obtain ⟨x, hx, y, hy, hxy⟩ := hB.2.2 _ _ (hmap u v huv)
    obtain ⟨x', rfl⟩ := strip hx
    obtain ⟨y', rfl⟩ := strip hy
    exact ⟨x', hx, y', hy, hxy⟩

/-- If adding a universal vertex gives a proper self-minor, the original graph has one. -/
theorem proper_of_cone_proper
    (h : ∃ B, IsSelfMinorModel (coneGraph G) B ∧ IsProperModel (coneGraph G) B) :
    ∃ A, IsSelfMinorModel G A ∧ IsProperModel G A := by
  classical
  obtain ⟨B, hB, hp⟩ := h
  let a : Option V := if h : ∃ z, none ∈ B z then h.choose else none
  let s : Equiv.Perm (Option V) := Equiv.swap none a
  have leftSwap : s none = a := Equiv.swap_apply_left _ _
  have rightSwap : s a = none := Equiv.swap_apply_right _ _
  have fixed {z : Option V} (hn : z ≠ none) (ha : z ≠ a) : s z = z :=
    Equiv.swap_apply_of_ne_of_ne hn ha
  have avoids (u : V) : s (some u) ≠ a := by
    rw [← leftSwap]
    exact s.injective.ne (Option.some_ne_none _)
  have sourceCases (z : Option V) : z = a ∨ ∃ u, s (some u) = z := by
    obtain ⟨z', rfl⟩ := s.surjective z
    cases z' with
    | none => exact .inl leftSwap
    | some u => exact .inr ⟨u, rfl⟩
  have safe (u : V) : none ∉ B (s (some u)) := by
    intro hn
    have hex : ∃ z, none ∈ B z := ⟨_, hn⟩
    have hne : s (some u) ≠ hex.choose := by simpa only [a, dif_pos hex] using avoids u
    exact Set.disjoint_left.mp (hB.2.1 hne) hn hex.choose_spec
  have hmap (u v : V) (huv : G.Adj u v) : (coneGraph G).Adj (s (some u)) (s (some v)) := by
    by_cases hu : some u = a
    · have hv : some v ≠ a := fun hv => huv.ne (Option.some.inj (hu.trans hv.symm))
      rw [hu, rightSwap, fixed (Option.some_ne_none _) hv]
      trivial
    · by_cases hv : some v = a
      · rw [hv, rightSwap, fixed (Option.some_ne_none _) hu]
        trivial
      · rw [fixed (Option.some_ne_none _) hu, fixed (Option.some_ne_none _) hv]
        exact huv
  let A (u : V) : Set V := some ⁻¹' B (s (some u))
  have hA : IsSelfMinorModel G A :=
    Rigidity.restrict_model hB (fun u => s (some u)) (s.injective.comp (Option.some_injective _))
      hmap safe
  refine ⟨A, hA, ?_⟩
  by_contra hnot
  obtain ⟨k, hk, hsingleton, reflect⟩ := Rigidity.singleton_of_not_proper hA hnot
  have kept (u : V) : B (s (some u)) = {some (k u)} := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, rfl⟩ := Option.ne_none_iff_exists.mp (fun e => safe u (e ▸ hz))
      have hx : x ∈ A u := hz
      rw [hsingleton, Set.mem_singleton_iff] at hx
      exact Set.mem_singleton_iff.mpr (congrArg some hx)
    · intro hz
      obtain rfl := Set.mem_singleton_iff.mp hz
      show k u ∈ A u
      rw [hsingleton]
      exact Set.mem_singleton _
  have removed : B a = {none} := by
    have onlyApex {z : Option V} (hz : z ∈ B a) : z = none := by
      by_contra hne
      obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists.mp hne
      obtain ⟨u, rfl⟩ := hk v
      have hm : some (k u) ∈ B (s (some u)) := by
        rw [kept]
        exact Set.mem_singleton _
      exact Set.disjoint_left.mp (hB.2.1 (avoids u).symm) hz hm
    obtain ⟨z⟩ := (hB.1 a).nonempty
    have hn : none ∈ B a := onlyApex z.property ▸ z.property
    ext z
    rw [Set.mem_singleton_iff]
    exact ⟨onlyApex, fun e => e.symm ▸ hn⟩
  have apexAdj (z : Option V) (hz : z ≠ a) : (coneGraph G).Adj a z := by
    cases ha : a with
    | none =>
      obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists.mp (fun e => hz (e.trans ha.symm))
      trivial
    | some w =>
      cases z with
      | none => trivial
      | some v =>
        have hsource : (coneGraph G).Adj (s (some w)) (s (some v)) := by
          rw [← ha, rightSwap, fixed (Option.some_ne_none _) hz]
          trivial
        obtain ⟨x, hx, y, hy, hxy⟩ := hB.2.2 _ _ hsource
        rw [kept, Set.mem_singleton_iff] at hx hy
        rw [hx, hy] at hxy
        exact reflect w v hxy
  rcases hp with ⟨x, hx⟩ | ⟨u, hu⟩ | ⟨u, v, x, y, huv, hno, hx, hy, hxy⟩
  · cases x with
    | none => exact hx a (by rw [removed]; exact Set.mem_singleton _)
    | some x =>
      obtain ⟨u, rfl⟩ := hk x
      exact hx _ (by rw [kept]; exact Set.mem_singleton _)
  · obtain ⟨x, hx, y, hy, hne⟩ := hu
    rcases sourceCases u with rfl | ⟨v, rfl⟩
    · rw [removed, Set.mem_singleton_iff] at hx hy
      exact hne (hx.trans hy.symm)
    · rw [kept, Set.mem_singleton_iff] at hx hy
      exact hne (hx.trans hy.symm)
  · apply hno
    rcases sourceCases u with rfl | ⟨u', rfl⟩
    · exact apexAdj v huv.symm
    · rcases sourceCases v with rfl | ⟨v', rfl⟩
      · exact (apexAdj _ huv).symm
      · rw [kept, Set.mem_singleton_iff] at hx hy
        rw [hx, hy] at hxy
        exact hmap u' v' (reflect u' v' hxy)

end SeymourFinite



namespace SeymourFinite

open OMA.S_opg_seymours_self_minor_conjecture

universe u

/-- The vertex type after adding `k` cone vertices to `V`. -/
def ConeVertices (V : Type u) : ℕ → Type u
  | 0 => V
  | k + 1 => Option (ConeVertices V k)

/-- Apply `coneGraph` successively `k` times. -/
def coneIterate {V : Type u} : (k : ℕ) → SimpleGraph V → SimpleGraph (ConeVertices V k)
  | 0, G => G
  | k + 1, G => coneGraph (coneIterate k G)

instance instCountableConeVertices {V : Type u} [Countable V] (k : ℕ) :
    Countable (ConeVertices V k) := by
  induction k with
  | zero => exact inferInstanceAs (Countable V)
  | succ k ih =>
    let _ : Countable (ConeVertices V k) := ih
    exact inferInstanceAs (Countable (Option (ConeVertices V k)))

instance instInfiniteConeVertices {V : Type u} [Infinite V] (k : ℕ) :
    Infinite (ConeVertices V k) := by
  induction k with
  | zero => exact inferInstanceAs (Infinite V)
  | succ k ih =>
    let _ : Infinite (ConeVertices V k) := ih
    exact inferInstanceAs (Infinite (Option (ConeVertices V k)))

private theorem isUniversal_cone_none {V : Type u} (G : SimpleGraph V) :
    (coneGraph G).IsUniversal none := by
  intro w h
  cases w with
  | none => exact (h rfl).elim
  | some w => exact trivial

private theorem isUniversal_cone_some {V : Type u} (G : SimpleGraph V) (v : V) :
    (coneGraph G).IsUniversal (some v) ↔ G.IsUniversal v := by
  constructor
  · intro h w hne
    exact h (fun heq => hne (Option.some.inj heq))
  · intro h w hne
    cases w with
    | none => exact trivial
    | some w => exact h (fun heq => hne (congrArg some heq))

/-- If `G` has no universal vertices, its `k`-fold cone has exactly `k` universal vertices. -/
theorem coneIterate_universal_vertices {V : Type u} (G : SimpleGraph V)
    (hG : ∀ v, ¬ G.IsUniversal v) (k : ℕ) :
    ∃ e : Fin k ↪ ConeVertices V k,
      ∀ v, (coneIterate k G).IsUniversal v ↔ v ∈ Set.range e := by
  induction k with
  | zero =>
    refine ⟨⟨Fin.elim0, fun {i} => Fin.elim0 i⟩, fun v => ⟨fun h => (hG v h).elim, ?_⟩⟩
    rintro ⟨i, _⟩
    exact Fin.elim0 i
  | succ k ih =>
    obtain ⟨e, he⟩ := ih
    let f : Fin (k + 1) → Option (ConeVertices V k) := Fin.cons none (fun i => some (e i))
    have hf : Function.Injective f :=
      Fin.cons_injective_of_injective (by simp) ((Option.some_injective _).comp e.injective)
    refine ⟨⟨f, hf⟩, ?_⟩
    intro v
    change (coneGraph (coneIterate k G)).IsUniversal v ↔ v ∈ Set.range f
    cases v with
    | none =>
      exact ⟨fun _ => ⟨0, by simp [f]⟩, fun _ => isUniversal_cone_none _⟩
    | some v =>
      rw [isUniversal_cone_some, he]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.succ, by simp [f]⟩
      · rintro ⟨i, hi⟩
        cases i using Fin.cases with
        | zero => simp [f] at hi
        | succ i => exact ⟨i, by simpa [f] using hi⟩

/-- Cancelling one cone in a proper self-minor model suffices to cancel any finite iteration. -/
theorem properModel_of_coneIterate
    (cancel : ∀ (W : Type u) (H : SimpleGraph W),
      (∃ B, IsSelfMinorModel (coneGraph H) B ∧ IsProperModel (coneGraph H) B) →
        ∃ B, IsSelfMinorModel H B ∧ IsProperModel H B)
    {V : Type u} (G : SimpleGraph V) (k : ℕ)
    (h : ∃ B, IsSelfMinorModel (coneIterate k G) B ∧ IsProperModel (coneIterate k G) B) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (cancel _ (coneIterate k G) h)

end SeymourFinite

open SeymourFinite

theorem OMA.solution : OMA.R_opg_seymours_self_minor_conjecture_R6.H2 := by
  intro k h V _ _ G hn
  exact properModel_of_coneIterate (fun _ _ => proper_of_cone_proper) G k
    (h _ _ (coneIterate_universal_vertices G hn k))
