import OMAStatements.S_mo_405329
import Mathlib

/-!
Plots are recovered from their generated charts by the local clause; an atlas has jointly
surjective charts (test the colimit property against `ULift Bool`), so its generated charts
contain the constants and form plots. The colimit property passes to generated charts through
the covering families and the compatibility of the cocone; preservation is local.
-/

open OMA.S_mo_405329 in
theorem OMA.solution : type_of% @OMA.S_mo_405329.main := by
  intro D
  have hgen : ∀ (X : Type _) (A : Charts D X) U p, A U p → generated D A U p := by
    intro X A U p hA
    unfold generated
    exact D.enlarge (D.top U) (fun V f hf _ => ⟨U, f, p, hf, hA, rfl⟩)
  have L1 : ∀ (X : Type _) (P : Charts D X), plots D P → generated D P = P := by
    intro X P hP
    obtain ⟨-, hres, hloc⟩ := hP
    funext U p
    apply propext
    constructor
    · intro hp
      unfold generated at hp
      refine hloc U p _ hp (fun V f _ hS => ?_)
      obtain ⟨W, g, q, hg, hq, e⟩ := hS
      rw [e]
      exact hres W V q g hq hg
    · intro hp
      unfold generated
      exact D.enlarge (D.top U)
        (fun V f hf _ => ⟨V, id, p ∘ f, D.ident V, hres U V p f hp hf, rfl⟩)
  have L2 : ∀ (X : Type _) (A : Charts D X), (∀ x : X, ∃ W q, A W q ∧ ∃ y, q y = x) →
      plots D (generated D A) := by
    intro X A hsurj
    refine ⟨fun x => ?_, fun U V p f hp hf => ?_, fun U p S hS h => ?_⟩
    · obtain ⟨W, q, hq, y, hy⟩ := hsurj x
      unfold generated
      exact D.enlarge (D.top D.point) (fun V f hf _ =>
        ⟨W, (fun _ => y) ∘ f, q, D.comp hf (D.const W y), hq, funext fun _ => hy.symm⟩)
    · unfold generated at hp ⊢
      have h1 := D.pull hf hp
      exact h1
    · unfold generated
      exact D.trans hS (fun V f hf hSf => h V f hf hSf)
  have L3 : ∀ (X : Type _) (A : Charts D X), atlas D A →
      ∀ x : X, ∃ W q, A W q ∧ ∃ y, q y = x := by
    intro X A hA x
    classical
    obtain ⟨k, -, huniq⟩ := hA (ULift Bool) (fun _ _ _ _ => ⟨true⟩)
      (fun _ _ _ _ _ _ _ _ _ => rfl)
    have h1 := huniq (fun _ => ⟨true⟩) (fun _ _ _ => rfl)
    have h2 := huniq (fun x' => ⟨decide (∃ W q, A W q ∧ ∃ y, q y = x')⟩)
      (fun U p hp => funext fun y => congrArg ULift.up (decide_eq_true ⟨U, p, hp, y, rfl⟩))
    have h3 := congrArg ULift.down (congrFun (h2.trans h1.symm) x)
    exact of_decide_eq_true h3
  refine ⟨fun X P hP => ⟨?_, L1 X P hP⟩, fun X A hA => ?_, fun X Y A B φ => ?_⟩
  · intro Y c hc
    obtain ⟨hpt, -, -⟩ := hP
    have d : D.pts D.point := D.one.default
    refine ⟨fun x => c D.point (fun _ => x) (hpt x) d, fun U p hp => funext fun y => ?_,
      fun k' hk' => funext fun x => ?_⟩
    · exact congrFun (hc D.point U (fun _ => p y) p (hpt (p y)) hp (fun _ => y) (D.const U y) rfl) d
    · exact congrFun (hk' D.point (fun _ => x) (hpt x)) d
  · have hplots := L2 X A (L3 X A hA)
    refine ⟨hplots, ?_, L1 X _ hplots⟩
    intro Y c hc
    obtain ⟨-, hres, -⟩ := hplots
    obtain ⟨k, hk, huniq⟩ := hA Y (fun U p hp => c U p (hgen X A U p hp))
      (fun U V p q hp hq f hf e => hc U V p q (hgen X A U p hp) (hgen X A V q hq) f hf e)
    refine ⟨k, fun U p hp => funext fun x => ?_,
      fun k' hk' => huniq k' (fun U p hp => hk' U p (hgen X A U p hp))⟩
    have hp' := hp
    unfold generated at hp'
    obtain ⟨V, f, hf, ⟨W, g, q, hg, hq, e⟩, y, rfl⟩ := D.jointly hp' x
    have h1 := hres U V p f hp hf
    have e1 := congrFun (hc V U (p ∘ f) p h1 hp f hf rfl) y
    have e2 := congrFun (hc V W (p ∘ f) q h1 (hgen X A W q hq) g hg e) y
    have e3 := congrFun (hk W q hq) (g y)
    have e4 := congrFun e y
    exact (congrArg k e4).trans (e3.trans (e2.symm.trans e1))
  · constructor
    · intro hh U p hp
      unfold generated at hp
      unfold generated
      refine D.trans hp (fun V f _ hS => ?_)
      obtain ⟨W, g, q, hg, hq, e⟩ := hS
      have h1 := hh W q hq
      unfold generated at h1
      have h2 := D.pull hg h1
      refine D.enlarge h2 (fun W' g' _ hW => ?_)
      obtain ⟨W2, g2, q2, a, b, e2⟩ := hW
      refine ⟨W2, g2, q2, a, b, ?_⟩
      show φ ∘ ((p ∘ f) ∘ g') = q2 ∘ g2
      rw [e]
      exact e2
    · intro hh U p hp
      exact hh U p (hgen X A U p hp)
