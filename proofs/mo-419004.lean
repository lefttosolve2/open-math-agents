import OMAStatements.S_mo_419004
import Mathlib

namespace MO419004

open Diffeology Topology ContDiff

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

open Classical in
/-- Boolean indicator of a set. -/
noncomputable def ind {α : Type*} (S : Set α) (y : α) : Bool := decide (y ∈ S)

lemma ind_true {α : Type*} (S : Set α) (y : α) : ind S y = true ↔ y ∈ S := by simp [ind]

lemma ind_false {α : Type*} (S : Set α) (y : α) : ind S y = false ↔ y ∉ S := by simp [ind]

/-- The preimage of `true` is locally closed on `u`. -/
def LC {n : ℕ} (u : Set (E n)) (p : E n → Bool) : Prop :=
  ∀ x ∈ u, ∃ V O N : Set (E n), IsOpen V ∧ IsOpen O ∧ IsOpen N ∧ x ∈ V ∧ V ⊆ u ∧
    ∀ y ∈ V, (p y = true → y ∈ O) ∧ (y ∈ N ↔ y ∈ O ∧ p y = false)

lemma LC_congr {n : ℕ} {u : Set (E n)} {p q : E n → Bool} (h : Set.EqOn p q u) (hp : LC u p) :
    LC u q := by
  intro x hx
  obtain ⟨V, O, N, hV, hO, hN, hxV, hVu, H⟩ := hp x hx
  refine ⟨V, O, N, hV, hO, hN, hxV, hVu, fun y hy => ?_⟩
  rw [← h (hVu hy)]
  exact H y hy

lemma LC_reparam {n m : ℕ} {u : Set (E n)} {v : Set (E m)} (hv : IsOpen v) {p : E n → Bool}
    {f : E m → E n} (h : Set.MapsTo f v u) (hp : LC u p) (hf : ContinuousOn f v) :
    LC v (p ∘ f) := by
  intro x hx
  obtain ⟨V, O, N, hV, hO, hN, hxV, hVu, H⟩ := hp (f x) (h hx)
  refine ⟨v ∩ f ⁻¹' V, v ∩ f ⁻¹' O, v ∩ f ⁻¹' N, hf.isOpen_inter_preimage hv hV,
    hf.isOpen_inter_preimage hv hO, hf.isOpen_inter_preimage hv hN, ⟨hx, hxV⟩,
    Set.inter_subset_left, ?_⟩
  rintro y ⟨hyv, hyV⟩
  obtain ⟨H1, H2⟩ := H (f y) hyV
  refine ⟨fun hpy => ⟨hyv, H1 hpy⟩, ⟨fun hyN => ?_, fun hyO => ?_⟩⟩
  · exact ⟨⟨hyv, (H2.1 hyN.2).1⟩, (H2.1 hyN.2).2⟩
  · exact ⟨hyv, H2.2 ⟨hyO.1.2, hyO.2⟩⟩

/-- The plots whose `true`-fibre is locally closed. -/
def core : DiffeologicalSpace.CorePlotsOn Bool where
  isPlotOn {n u} _ p := LC u p
  isPlotOn_congr := by
    intros
    rename_i h
    exact ⟨LC_congr h, LC_congr h.symm⟩
  isPlot_const b := by
    intro x _
    refine ⟨Set.univ, {_y | b = true}, ∅, isOpen_univ, ?_, isOpen_empty, Set.mem_univ _,
      Set.subset_univ _, ?_⟩
    · cases b <;> simp
    · intro y _
      cases b <;> simp
  isPlotOn_reparam := fun hv _ _ h hp hf => LC_reparam hv h hp hf.continuousOn
  locality := fun {n u} hu p hp => by
    intro x hx
    obtain ⟨v, hv, hxv, hLC⟩ := hp x hx
    obtain ⟨V, O, N, hV, hO, hN, hxV, hVv, H⟩ := hLC x hxv
    exact ⟨V ∩ u, O, N, hV.inter hu, hO, hN, ⟨hxV, hx⟩, Set.inter_subset_right,
      fun y hy => H y hy.1⟩

/-- All maps are plots. -/
def D1 : DiffeologicalSpace Bool where
  plots _ := Set.univ
  constant_plots _ := Set.mem_univ _
  plot_reparam _ _ := Set.mem_univ _
  locality _ := Set.mem_univ _

def D2 : DiffeologicalSpace Bool := DiffeologicalSpace.ofCorePlotsOn core

/-- The line through the first coordinate. -/
noncomputable def ι (t : ℝ) : E 1 := t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

lemma ι_cont : Continuous ι := continuous_id.smul continuous_const

lemma ι_apply (t : ℝ) : (ι t) 0 = t := by simp [ι]

lemma ι_zero : ι 0 = 0 := by simp [ι]

def Z : Set (E 1) := {y | y 0 = 0}

lemma Z_closed : IsClosed Z := by
  have hc : Continuous fun y : E 1 => y 0 := by fun_prop
  exact isClosed_singleton.preimage hc

lemma Z_not_open : ¬ IsOpen Z := by
  intro h
  have h' : IsOpen (ι ⁻¹' Z) := h.preimage ι_cont
  have he : ι ⁻¹' Z = {0} := by
    ext t
    simp [Z, ι_apply]
  rw [he] at h'
  exact not_isOpen_singleton (0 : ℝ) h'

lemma general (D : DiffeologicalSpace Bool) (hp : @IsPlot _ D 1 (ind Z))
    (hq : @IsPlot _ D 1 (ind Zᶜ)) :
    D.dTopology = ⊤ ∧ ∀ f : Bool → ℝ, (@DSmooth Bool ℝ D _ f ↔ f false = f true) := by
  constructor
  · refine eq_top_iff.2 (fun s hs => ?_)
    rw [TopologicalSpace.isOpen_top_iff]
    have h0 : IsOpen (ind Z ⁻¹' s) := (@isOpen_iff_preimages_plots _ D s).1 hs 1 _ hp
    have h1 : IsOpen (ind Zᶜ ⁻¹' s) := (@isOpen_iff_preimages_plots _ D s).1 hs 1 _ hq
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · right
      ext b
      cases b <;> simp [ht, hf]
    · exfalso
      apply Z_not_open
      have he : ind Z ⁻¹' s = Z := by
        ext y
        by_cases hy : y ∈ Z
        · simp [(ind_true Z y).2 hy, ht, hy]
        · simp [(ind_false Z y).2 hy, hf, hy]
      rwa [he] at h0
    · exfalso
      apply Z_not_open
      have he : ind Zᶜ ⁻¹' s = Z := by
        ext y
        by_cases hy : y ∈ Z
        · simp [(ind_false Zᶜ y).2 (by simpa using hy), hf, hy]
        · simp [(ind_true Zᶜ y).2 hy, ht, hy]
      rwa [he] at h1
    · left
      ext b
      cases b <;> simp [ht, hf]
  · intro f
    constructor
    · intro hf
      by_contra hne
      have hpl : ContDiff ℝ ∞ (f ∘ ind Z) := hf 1 _ hp
      have hcl : IsClosed ((f ∘ ind Z) ⁻¹' {f false}) := isClosed_singleton.preimage hpl.continuous
      have he : (f ∘ ind Z) ⁻¹' {f false} = Zᶜ := by
        ext y
        by_cases hy : y ∈ Z
        · simp [(ind_true Z y).2 hy, hy, Ne.symm hne]
        · simp [(ind_false Z y).2 hy, hy]
      rw [he] at hcl
      exact Z_not_open (by simpa using hcl.isOpen_compl)
    · intro h
      have hf : f = fun _ => f true := by
        funext b
        cases b
        · exact h
        · rfl
      rw [hf]
      exact @dSmooth_const Bool ℝ D _ (f true)

lemma plot_Z : LC Set.univ (ind Z) := by
  intro x _
  refine ⟨Set.univ, Set.univ, Zᶜ, isOpen_univ, isOpen_univ, Z_closed.isOpen_compl, Set.mem_univ _,
    Set.subset_univ _, fun y _ => ?_⟩
  simp [ind_false]

lemma plot_Zc : LC Set.univ (ind Zᶜ) := by
  intro x _
  refine ⟨Set.univ, Zᶜ, ∅, isOpen_univ, Z_closed.isOpen_compl, isOpen_empty, Set.mem_univ _,
    Set.subset_univ _, fun y _ => ?_⟩
  simp [ind_true, ind_false]

def Q : Set (E 1) := {y | ¬ Irrational (y 0)}

lemma not_plot_Q : ¬ LC Set.univ (ind Q) := by
  intro h
  obtain ⟨V, O, N, hV, hO, hN, hxV, -, H⟩ := h 0 (Set.mem_univ _)
  have h0Q : (0 : E 1) ∈ Q := by simp [Q]
  have h0O : (0 : E 1) ∈ O := (H 0 hxV).1 ((ind_true Q 0).2 h0Q)
  have hA : IsOpen (ι ⁻¹' (O ∩ V)) := (hO.inter hV).preimage ι_cont
  have hU : IsOpen (ι ⁻¹' (N ∩ V)) := (hN.inter hV).preimage ι_cont
  have h0A : (0 : ℝ) ∈ ι ⁻¹' (O ∩ V) := by
    show ι 0 ∈ O ∩ V
    rw [ι_zero]; exact ⟨h0O, hxV⟩
  obtain ⟨ε, hε, hεA⟩ := Metric.isOpen_iff.1 hA 0 h0A
  obtain ⟨r, hr, hr0, hrε⟩ := exists_irrational_btwn hε
  have hrA : ι r ∈ O ∩ V := hεA (by simp [Real.dist_eq, abs_of_pos hr0, hrε])
  have hrQ : ι r ∉ Q := by simpa [Q, ι_apply] using hr
  have hrN : ι r ∈ N := (H (ι r) hrA.2).2.2 ⟨hrA.1, (ind_false Q _).2 hrQ⟩
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU r ⟨hrN, hrA.2⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r < r + δ by linarith)
  have hqU : ι (q : ℝ) ∈ N ∩ V :=
    hδU (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  have hqf : ind Q (ι (q : ℝ)) = false := ((H _ hqU.2).2.1 hqU.1).2
  have hqQ : ι (q : ℝ) ∉ Q := (ind_false Q _).1 hqf
  apply hqQ
  simp [Q, ι_apply]

end MO419004

open MO419004 Diffeology in
theorem OMA.solution : type_of% @OMA.S_mo_419004.main := by
  have g1 := general D1 (Set.mem_univ _) (Set.mem_univ _)
  have g2 := general D2 plot_Z plot_Zc
  refine ⟨D1, D2, g1.1, g2.1, g1.2, g2.2, ?_⟩
  intro h
  exact not_plot_Q (h 1 (ind Q) (Set.mem_univ _))
