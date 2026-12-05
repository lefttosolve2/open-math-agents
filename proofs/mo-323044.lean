import OMAStatements.S_mo_323044

/-!
Diffeological spaces and Sikorski differential spaces (MathOverflow 323044).

* If `P` is a diffeology, every basic open set `g ⁻¹' V` of the functional topology meets each
  plot domain in an open set (since `g ∘ p` is continuous), and this property is stable under
  finite intersections and arbitrary unions, so every functionally open set is plot-open.
  The functions of `P` are closed under smooth composition (`contDiffOn_pi` plus
  `ContDiff.comp_contDiffOn`), and they satisfy the locality axiom because smoothness is local
  and the preimage of a functionally open set under a plot is open.
* The plots of any family form a diffeology: constants, restriction, smooth precomposition and
  locality all follow from the corresponding facts about `ContDiffOn`.
* The adjunction statement is a reordering of quantifiers.
* On `Bool`, take `P` = all maps and `Q` = maps whose preimage of `true` is open. Both are
  diffeologies, and both have only the constant functions as smooth functions (the step function
  `x ↦ decide (0 < x 0)` is a `Q`-plot). `{true}` is `Q`-plot-open but not `P`-plot-open
  (the indicator of a point is a `P`-plot), and the functional topology of the constants is
  indiscrete, so `{true}` is not open in it.
-/

namespace OMA.S_mo_323044.Proof
open OMA.S_mo_323044 Set
open scoped ContDiff

theorem fopen {X : Type} (P : Plots X) (s : Set X)
    (hs : (functionTopology (functions P)).IsOpen s) : plotOpen P s := by
  change TopologicalSpace.GenerateOpen _ s at hs
  induction hs with
  | basic s hs =>
    obtain ⟨g, hg, V, hV, rfl⟩ := hs
    intro n U hU p hp
    exact (hg n U hU p hp).continuousOn.isOpen_inter_preimage hU hV
  | univ => intro n U hU p hp; simpa using hU
  | inter s t _ _ ihs iht =>
    intro n U hU p hp
    have := (ihs n U hU p hp).inter (iht n U hU p hp)
    convert this using 1
    ext x; simp only [mem_inter_iff, mem_preimage]; tauto
  | sUnion S _ ih =>
    intro n U hU p hp
    rw [Set.preimage_sUnion, Set.inter_iUnion₂]
    exact isOpen_biUnion fun t ht => ih t ht n U hU p hp

theorem part1 (X : Type) (P : Plots X) (_hP : IsDiffeology P) :
    IsSikorski (functions P) ∧
      ∀ s, (functionTopology (functions P)).IsOpen s → plotOpen P s := by
  refine ⟨⟨?_, ?_⟩, fun s hs => fopen P s hs⟩
  · intro k f h hf hh n U hU p hp
    have h1 : ContDiffOn ℝ ∞ (fun y (i : Fin k) => f i (p y)) U :=
      contDiffOn_pi.2 fun i => hf i n U hU p hp
    exact hh.comp_contDiffOn h1
  · intro g hg n U hU p hp
    apply contDiffOn_of_locally_contDiffOn
    intro y hy
    obtain ⟨V, hV, hyV, f, hf, hgf⟩ := hg (p y)
    refine ⟨U ∩ p ⁻¹' V, fopen P V hV n U hU p hp, ⟨hy, hyV⟩, ?_⟩
    refine ((hf n U hU p hp).mono inter_subset_left).congr ?_
    intro z hz
    exact hgf hz.2.2

theorem part2 (X : Type) (F : Family X) (_hF : IsSikorski F) : IsDiffeology (plots F) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n U _ x g _
    exact contDiffOn_const
  · intro n U _ p q hpq hp g hg
    exact (hp g hg).congr fun z hz => by simp [Function.comp, hpq hz]
  · intro n m U V _ _ p f hmap hf hp g hg
    exact (hp g hg).comp hf hmap
  · intro n U _ p hloc g hg
    apply contDiffOn_of_locally_contDiffOn
    intro x hx
    obtain ⟨V, hV, hxV, _, hp⟩ := hloc x hx
    exact ⟨V, hV, hxV, (hp g hg).mono inter_subset_right⟩

def PP : Plots Bool := fun _ _ _ => True
def QQ : Plots Bool := fun _ U p => IsOpen (U ∩ p ⁻¹' {true})

theorem QQ_diff : IsDiffeology QQ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n U hU x
    show IsOpen (U ∩ (fun _ => x) ⁻¹' {true})
    by_cases hx : x = true
    · simpa [hx] using hU
    · simp [hx]
  · intro n U _ p q hpq hp
    show IsOpen (U ∩ q ⁻¹' {true})
    have : U ∩ q ⁻¹' {true} = U ∩ p ⁻¹' {true} := by
      ext z
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by simpa [hpq h1] using h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by simpa [hpq h1] using h2⟩
    rw [this]; exact hp
  · intro n m U V _ hV p f hmap hf hp
    show IsOpen (V ∩ (p ∘ f) ⁻¹' {true})
    have := hf.continuousOn.isOpen_inter_preimage hV hp
    have e : V ∩ (p ∘ f) ⁻¹' {true} = V ∩ f ⁻¹' (U ∩ p ⁻¹' {true}) := by
      apply Set.ext
      intro z
      exact ⟨fun h => ⟨h.1, hmap h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    rw [e]
    exact this
  · intro n U _ p hloc
    show IsOpen (U ∩ p ⁻¹' {true})
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨V, _, hyV, hVU, hp⟩ := hloc y hy.1
    refine ⟨V ∩ p ⁻¹' {true}, ?_, hp, ⟨hyV, hy.2⟩⟩
    rintro z ⟨h1, h2⟩
    exact ⟨hVU h1, h2⟩

theorem QQ_const (g : Bool → ℝ) (hg : functions QQ g) : g true = g false := by
  have hpl : QQ 1 univ (fun x => decide (0 < x 0)) := by
    show IsOpen (univ ∩ (fun x : E 1 => decide (0 < x 0)) ⁻¹' {true})
    have : univ ∩ (fun x : E 1 => decide (0 < x 0)) ⁻¹' {true} = {x : E 1 | 0 < x 0} := by
      ext x; simp
    rw [this]
    exact isOpen_lt continuous_const (continuous_apply 0)
  have hc := (hg 1 univ isOpen_univ _ hpl).continuousOn
  rw [continuousOn_univ] at hc
  have hcont : Continuous (fun t : ℝ => g (decide (0 < t))) :=
    hc.comp (continuous_pi fun _ => continuous_id : Continuous (fun t : ℝ => (fun _ => t : E 1)))
  have hcl : IsClosed ((fun t : ℝ => g (decide (0 < t))) ⁻¹' {g true}) :=
    isClosed_singleton.preimage hcont
  have hsub : Ioi (0 : ℝ) ⊆ (fun t : ℝ => g (decide (0 < t))) ⁻¹' {g true} := by
    intro t ht
    simp [show (0 : ℝ) < t from ht]
  have h0 := hcl.closure_subset_iff.2 hsub (by rw [closure_Ioi]; exact Set.mem_Ici.2 le_rfl)
  have h1 : g (decide ((0 : ℝ) < 0)) = g true := h0
  simpa using h1.symm

theorem const_fun (g : Bool → ℝ) (h : g true = g false) : functions PP g := by
  intro n U _ p _
  have : g ∘ p = fun _ => g false := by
    funext z; simp only [Function.comp]; cases p z <;> simp [h]
  rw [this]; exact contDiffOn_const

theorem part4 : ∃ P Q : Plots Bool, IsDiffeology P ∧ IsDiffeology Q ∧ functions P = functions Q ∧
      plotOpen Q {true} ∧ ¬ plotOpen P {true} ∧
      ¬ (functionTopology (functions Q)).IsOpen {true} := by
  refine ⟨PP, QQ, ?_, QQ_diff, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> trivial
  · funext g
    apply propext
    constructor
    · intro hg n U hU p _
      exact hg n U hU p trivial
    · intro hg
      exact const_fun g (QQ_const g hg)
  · intro n U _ p hp
    exact hp
  · intro h
    have := h 1 univ isOpen_univ (fun x => decide (x = 0)) trivial
    have e : univ ∩ (fun x : E 1 => decide (x = 0)) ⁻¹' {true} = {0} := by
      ext x; simp
    rw [e] at this
    exact not_isOpen_singleton (0 : E 1) this
  · intro h
    have htop : functionTopology (functions QQ) = ⊤ := by
      apply top_unique
      rw [functionTopology, TopologicalSpace.le_generateFrom_iff_subset_isOpen]
      rintro s ⟨g, hg, V, _, rfl⟩
      show @IsOpen Bool ⊤ (g ⁻¹' V)
      rw [TopologicalSpace.isOpen_top_iff]
      have hgc := QQ_const g hg
      by_cases hv : g false ∈ V
      · right; ext b; cases b <;> simp [hgc, hv]
      · left; ext b; cases b <;> simp [hgc, hv]
    rw [htop] at h
    have h' : @IsOpen Bool ⊤ ({true} : Set Bool) := h
    rcases (TopologicalSpace.isOpen_top_iff _).1 h' with h | h
    · exact (Set.singleton_ne_empty true) h
    · have : false ∈ ({true} : Set Bool) := by rw [h]; trivial
      simp at this

end OMA.S_mo_323044.Proof

open OMA.S_mo_323044.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_323044.main := by
  refine ⟨part1, part2, ?_, part4⟩
  intro X P F
  constructor
  · intro h n U hU p hp g hg
    exact h g hg n U hU p hp
  · intro h g hg n U hU p hp
    exact h n U hU p hp g hg
