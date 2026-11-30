import OMAStatements.S_mo_289875

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace Mo289875Sol

open OMA.S_mo_289875

section Helpers

variable {A : Type u} [Ring A] [Algebra ℂ A]

private lemma bounded_mono {L₁ L₂ : ℕ} {f : Family A} (h : L₁ ≤ L₂) (hf : Bounded L₁ f) :
    Bounded L₂ f := fun x hx => hf x (lt_of_le_of_lt h hx)

private lemma cochains_zero (r : ℕ) : Cochains (A := A) r (fun _ => 0) := by
  refine ⟨rfl, fun n => ⟨0, fun _ => rfl⟩, fun _ _ _ => rfl⟩

private lemma bounded_zero (L : ℕ) : Bounded (A := A) L (fun _ => 0) := fun _ _ => rfl

private lemma differential_zero (x : List A) : differential (A := A) (fun _ => 0) x = 0 := by
  unfold differential
  by_cases h1 : x.isEmpty <;> by_cases h2 : x.length - 1 = 0 <;> simp [h1, h2]

private lemma cochains_neg {r : ℕ} {f : Family A} (hf : Cochains r f) :
    Cochains r (fun x => -f x) := by
  rcases hf with ⟨h0, hml, hpar⟩
  refine ⟨by simp [h0], fun n => ?_, fun n hn x => by dsimp only; rw [hpar n hn x, neg_zero]⟩
  obtain ⟨φ, hφ⟩ := hml n
  exact ⟨-φ, fun x => by dsimp only; rw [hφ x]; rfl⟩

private lemma bounded_neg {L : ℕ} {f : Family A} (hf : Bounded L f) :
    Bounded L (fun x => -f x) := fun x hx => by simp [hf x hx]

private lemma differential_neg (f : Family A) (x : List A) :
    differential (fun y => -f y) x = -differential f x := by
  unfold differential
  by_cases h1 : x.isEmpty
  · simp [h1]
  · by_cases h2 : x.length - 1 = 0
    · simp [h1, h2, Finset.sum_neg_distrib, mul_neg]; ring
    · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, mul_neg, Finset.sum_neg_distrib]
      have hconnes :
          (∑ j ∈ Finset.range (x.length - 1 + 1),
            (-1 : ℂ) ^ ((x.length - 1) * j) *
              (-f (1 :: x.rotate j) -
                -((-1 : ℂ) ^ (x.length - 1 + 1) * f ((1 :: x.rotate j).rotate (x.length - 1 + 1))))) =
          -(∑ j ∈ Finset.range (x.length - 1 + 1),
            (-1 : ℂ) ^ ((x.length - 1) * j) *
              (f (1 :: x.rotate j) -
                (-1 : ℂ) ^ (x.length - 1 + 1) * f ((1 :: x.rotate j).rotate (x.length - 1 + 1)))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hconnes]
      ring

private lemma cochains_add {r : ℕ} {f g : Family A} (hf : Cochains r f) (hg : Cochains r g) :
    Cochains r (fun x => f x + g x) := by
  rcases hf with ⟨hf0, hfml, hfpar⟩
  rcases hg with ⟨hg0, hgml, hgpar⟩
  refine ⟨by simp [hf0, hg0], fun n => ?_, fun n hn x => by dsimp only; rw [hfpar n hn x, hgpar n hn x, add_zero]⟩
  obtain ⟨φ, hφ⟩ := hfml n
  obtain ⟨ψ, hψ⟩ := hgml n
  exact ⟨φ + ψ, fun x => by dsimp only; rw [hφ x, hψ x]; rfl⟩

private lemma bounded_add {L₁ L₂ : ℕ} {f g : Family A} (hf : Bounded L₁ f) (hg : Bounded L₂ g) :
    Bounded (max L₁ L₂) (fun x => f x + g x) := fun x hx => by
  have h1 : L₁ < x.length := lt_of_le_of_lt (le_max_left L₁ L₂) hx
  have h2 : L₂ < x.length := lt_of_le_of_lt (le_max_right L₁ L₂) hx
  simp [hf x h1, hg x h2]

private lemma differential_add (f g : Family A) (x : List A) :
    differential (fun y => f y + g y) x = differential f x + differential g x := by
  letI : Inhabited A := ⟨0⟩
  unfold differential
  by_cases h1 : x.isEmpty
  · simp [h1]
  · by_cases h2 : x.length - 1 = 0
    · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, zero_add]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
      have hsum1 :
          (∑ i ∈ Finset.range (x.length - 1), (-1 : ℂ) ^ i *
              (f (x.take i ++ [x[i]! * x[i + 1]!] ++ x.drop (i + 2)) +
               g (x.take i ++ [x[i]! * x[i + 1]!] ++ x.drop (i + 2)))) =
          (∑ i ∈ Finset.range (x.length - 1), (-1 : ℂ) ^ i *
              f (x.take i ++ [x[i]! * x[i + 1]!] ++ x.drop (i + 2))) +
          (∑ i ∈ Finset.range (x.length - 1), (-1 : ℂ) ^ i *
              g (x.take i ++ [x[i]! * x[i + 1]!] ++ x.drop (i + 2))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      have hsum2 :
          (∑ j ∈ Finset.range (x.length - 1 + 1), (-1 : ℂ) ^ ((x.length - 1) * j) *
              ((f (1 :: x.rotate j) + g (1 :: x.rotate j)) -
               (-1 : ℂ) ^ (x.length - 1 + 1) *
                 (f ((1 :: x.rotate j).rotate (x.length - 1 + 1)) +
                  g ((1 :: x.rotate j).rotate (x.length - 1 + 1))))) =
          (∑ j ∈ Finset.range (x.length - 1 + 1), (-1 : ℂ) ^ ((x.length - 1) * j) *
              (f (1 :: x.rotate j) -
               (-1 : ℂ) ^ (x.length - 1 + 1) * f ((1 :: x.rotate j).rotate (x.length - 1 + 1)))) +
          (∑ j ∈ Finset.range (x.length - 1 + 1), (-1 : ℂ) ^ ((x.length - 1) * j) *
              (g (1 :: x.rotate j) -
               (-1 : ℂ) ^ (x.length - 1 + 1) * g ((1 :: x.rotate j).rotate (x.length - 1 + 1)))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hsum1, hsum2]
      ring

private lemma periodicBoundary_refl {r : Fin 2} (z : Cycles A r) :
    PeriodicBoundary z z :=
  ⟨0, fun _ => 0, cochains_zero _, bounded_zero 0, fun x => by simp [differential_zero]⟩

private lemma periodicBoundary_symm {r : Fin 2} {z w : Cycles A r}
    (h : PeriodicBoundary z w) : PeriodicBoundary w z := by
  rcases h with ⟨L, f, hcf, hbf, hdiff⟩
  refine ⟨L, fun x => -f x, cochains_neg hcf, bounded_neg hbf, fun x => ?_⟩
  rw [differential_neg, ← hdiff x]
  ring

private lemma periodicBoundary_trans {r : Fin 2} {z w u : Cycles A r}
    (h1 : PeriodicBoundary z w) (h2 : PeriodicBoundary w u) : PeriodicBoundary z u := by
  rcases h1 with ⟨L₁, f, hcf, hbf, hdiff1⟩
  rcases h2 with ⟨L₂, g, hcg, hbg, hdiff2⟩
  refine ⟨max L₁ L₂, fun x => f x + g x, cochains_add hcf hcg, bounded_add hbf hbg, fun x => ?_⟩
  rw [differential_add, ← hdiff1 x, ← hdiff2 x]
  ring

private lemma eq_quot_periodicBoundary_iff {r : Fin 2} {z w : Cycles A r} :
    Quot.mk (@PeriodicBoundary A _ _ r) z = Quot.mk (@PeriodicBoundary A _ _ r) w ↔
      PeriodicBoundary z w := by
  constructor
  · intro h
    have heqv := Quot.eq.mp h
    clear h
    induction heqv with
    | rel _ _ hr => exact hr
    | refl _ => exact periodicBoundary_refl _
    | symm _ _ _ ih => exact periodicBoundary_symm ih
    | trans _ _ _ _ _ ih1 ih2 => exact periodicBoundary_trans ih1 ih2
  · exact Quot.sound

private def toPeriodic (r : Fin 2) :
    Quot (@AtCommonStage A _ _ r) → Quot (@PeriodicBoundary A _ _ r) :=
  Quot.lift (fun s => Quot.mk _ s.2.val) fun _ _ ⟨m, _, _, hbv⟩ =>
    Quot.sound ⟨2 * m + r.val, hbv⟩

private lemma toPeriodic_bijective (r : Fin 2) : Function.Bijective (toPeriodic (A := A) r) := by
  constructor
  · intro a b
    refine Quot.inductionOn a fun s => ?_
    refine Quot.inductionOn b fun t hst => ?_
    have hpb : PeriodicBoundary s.2.val t.2.val :=
      eq_quot_periodicBoundary_iff.mp hst
    rcases hpb with ⟨L, f, hcf, hbf, hdiff⟩
    apply Quot.sound
    refine ⟨max (max s.1 t.1) L, le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _), f, hcf, ?_, hdiff⟩
    refine bounded_mono ?_ hbf
    have hL : L ≤ max (max s.1 t.1) L := le_max_right _ _
    omega
  · intro y
    refine Quot.inductionOn y fun z => ?_
    obtain ⟨L, hL⟩ := z.property.2.1
    refine ⟨Quot.mk _ ⟨L, ⟨z, bounded_mono (by omega) hL⟩⟩, rfl⟩

end Helpers

end Mo289875Sol

theorem OMA.solution : type_of% @OMA.S_mo_289875.main := by
  intro A _ _ r
  exact ⟨Equiv.ofBijective _ (Mo289875Sol.toPeriodic_bijective (A := A) r), fun _ => rfl⟩
