import OMAStatements.S_mo_191545
import Mathlib

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace OMA.Aux191545
open OMA.S_mo_191545 Cardinal

lemma adequate_nonempty {S : Baire → Baire → Prop} {X : Set Baire} (h : IsAdequate S X) :
    X.Nonempty := by
  obtain ⟨y, hy, _⟩ := h (fun _ => 0)
  exact ⟨y, hy⟩

lemma charNum_spec (S : Baire → Baire → Prop) (hX : ∃ X, IsAdequate S X) :
    (∃ X, IsAdequate S X ∧ #X = charNum S) ∧ ∀ X, IsAdequate S X → charNum S ≤ #X := by
  obtain ⟨X, hXa⟩ := hX
  have hne : ({κ : Cardinal.{0} | ∃ X : Set Baire, IsAdequate S X ∧ #X = κ}).Nonempty :=
    ⟨#X, X, hXa, rfl⟩
  refine ⟨?_, fun Y hY => csInf_le' ⟨Y, hY, rfl⟩⟩
  obtain ⟨X0, h0, h1⟩ := csInf_mem hne
  exact ⟨X0, h0, h1⟩

lemma charNum_ne_zero (S : Baire → Baire → Prop) (hX : ∃ X, IsAdequate S X) : charNum S ≠ 0 := by
  obtain ⟨⟨X0, h0, hc⟩, _⟩ := charNum_spec S hX
  rw [← hc]
  obtain ⟨x, hx⟩ := adequate_nonempty h0
  exact mk_ne_zero_iff.mpr ⟨⟨x, hx⟩⟩

lemma surj_iff (S : Baire → Baire → Prop) (hX : ∃ X, IsAdequate S X) (κ : Cardinal.{0}) :
    CardSurjOnAdequate S κ ↔ κ ≠ 0 ∧ κ ≤ charNum S := by
  obtain ⟨⟨X0, h0, hc⟩, hle⟩ := charNum_spec S hX
  constructor
  · intro h
    obtain ⟨f, hf⟩ := h X0 h0
    obtain ⟨x, hx⟩ := adequate_nonempty h0
    refine ⟨?_, ?_⟩
    · rw [← mk_out κ]
      exact mk_ne_zero_iff.mpr ⟨f ⟨x, hx⟩⟩
    · rw [← hc, ← mk_out κ]
      exact mk_le_of_surjective hf
  · rintro ⟨hne, hκ⟩ X hXa
    have h1 : κ ≤ #X := hκ.trans (hle X hXa)
    rw [← mk_out κ] at h1 hne
    obtain ⟨g⟩ := (le_def _ _).mp h1
    have : Nonempty κ.out := mk_ne_zero_iff.mp hne
    exact ⟨Function.invFun g, Function.invFun_surjective g.injective⟩

lemma inj_iff (S : Baire → Baire → Prop) (hX : ∃ X, IsAdequate S X) (κ : Cardinal.{0}) :
    CardInjOnAdequate S κ ↔ κ ≤ charNum S := by
  obtain ⟨⟨X0, h0, hc⟩, hle⟩ := charNum_spec S hX
  constructor
  · intro h
    obtain ⟨f, hf⟩ := h X0 h0
    rw [← hc, ← mk_out κ]
    exact (le_def _ _).mpr ⟨⟨f, hf⟩⟩
  · intro hκ X hXa
    have h1 : κ ≤ #X := hκ.trans (hle X hXa)
    rw [← mk_out κ] at h1
    obtain ⟨g⟩ := (le_def _ _).mp h1
    exact ⟨g, g.injective⟩

lemma theta_eq (S : Baire → Baire → Prop) (hX : ∃ X, IsAdequate S X) :
    thetaSurj S = charNum S := by
  unfold thetaSurj
  have : {κ : Cardinal.{0} | CardSurjOnAdequate S κ} = {κ | κ ≠ 0 ∧ κ ≤ charNum S} :=
    Set.ext fun κ => surj_iff S hX κ
  rw [this]
  exact IsGreatest.csSup_eq ⟨⟨charNum_ne_zero S hX, le_rfl⟩, fun κ hκ => hκ.2⟩

lemma thetaInj_eq (S : Baire → Baire → Prop) (hX : ∃ X, IsAdequate S X) :
    thetaInj S = charNum S := by
  unfold thetaInj
  have : {κ : Cardinal.{0} | CardInjOnAdequate S κ} = {κ | κ ≤ charNum S} :=
    Set.ext fun κ => inj_iff S hX κ
  rw [this]
  exact IsGreatest.csSup_eq ⟨show charNum S ≤ charNum S from le_rfl, fun κ hκ => hκ⟩

lemma image_adequate {S T : Baire → Baire → Prop} {φm φp : Baire → Baire}
    (h : ∀ x y, T (φm x) y → S x (φp y)) {Y : Set Baire} (hY : IsAdequate T Y) :
    IsAdequate S (φp '' Y) := by
  intro x
  obtain ⟨y, hy, hT⟩ := hY (φm x)
  exact ⟨φp y, ⟨y, hy, rfl⟩, h x y hT⟩

lemma part1 (S T : Baire → Baire → Prop) (hST : TukeyReduction S T) :
    (∀ α : Type, SurjOnAdequate S α → SurjOnAdequate T α) ∧
      ((∃ Y, IsAdequate T Y) → thetaSurj S ≤ thetaSurj T) := by
  obtain ⟨φm, φp, h⟩ := hST
  refine ⟨fun α hS Y hY => ?_, fun hY => ?_⟩
  · obtain ⟨f, hf⟩ := hS _ (image_adequate h hY)
    let g : Y → φp '' Y := fun y => ⟨φp y, y, y.2, rfl⟩
    have hg : Function.Surjective g := by
      rintro ⟨_, y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
    exact ⟨f ∘ g, hf.comp hg⟩
  · obtain ⟨Y, hYa⟩ := hY
    have hSX : ∃ X, IsAdequate S X := ⟨_, image_adequate h hYa⟩
    rw [theta_eq S hSX, theta_eq T ⟨Y, hYa⟩]
    obtain ⟨⟨Y0, h0, hc⟩, _⟩ := charNum_spec T ⟨Y, hYa⟩
    rw [← hc]
    exact ((charNum_spec S hSX).2 _ (image_adequate h h0)).trans mk_image_le

lemma univ_adequate_eq : IsAdequate Eq (Set.univ : Set Baire) := fun x => ⟨x, trivial, rfl⟩

lemma mk_baire : #Baire = Cardinal.continuum := by
  rw [show Baire = (ℕ → ℕ) from rfl, mk_arrow]
  simp [aleph0_power_aleph0]

lemma no_countable (X : Set Baire) (hX : IsAdequate unboundedRel X) : ¬ X.Countable := by
  intro hc
  obtain ⟨e, he⟩ := hc.exists_eq_range (adequate_nonempty hX)
  let x : Baire := fun n => ∑ k ∈ Finset.range (n + 1), e k n
  obtain ⟨y, hy, hny⟩ := hX x
  rw [he] at hy
  obtain ⟨k, rfl⟩ := hy
  apply hny
  refine ⟨k, fun n hn => ?_⟩
  show e k n ≤ ∑ j ∈ Finset.range (n + 1), (e j : ℕ → ℕ) n
  exact Finset.single_le_sum (f := fun j => (e j : ℕ → ℕ) n) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (by omega))

end OMA.Aux191545

open OMA.S_mo_191545 OMA.Aux191545 Cardinal in
/-- Θ_S equals the least size of an adequate set (surjections onto κ.out exist iff 1 ≤ κ ≤ |X|); Tukey maps push adequate sets forward; unbounded families are uncountable by a diagonal sum. -/
theorem OMA.solution : type_of% @OMA.S_mo_191545.main := by
  have univU : IsAdequate unboundedRel (Set.univ : Set Baire) := by
    intro x
    refine ⟨fun n => x n + 1, trivial, ?_⟩
    rintro ⟨N, hN⟩
    have := hN N le_rfl
    simp only at this
    omega
  have univD : IsAdequate domRel (Set.univ : Set Baire) := fun x => ⟨x, trivial, 0, fun _ _ => le_rfl⟩
  have tUD : TukeyReduction unboundedRel domRel := by
    refine ⟨fun x n => x n + 1, id, fun x y hxy hyx => ?_⟩
    obtain ⟨N1, h1⟩ := hxy
    obtain ⟨N2, h2⟩ := hyx
    have a := h1 (max N1 N2) (le_max_left _ _)
    have b := h2 (max N1 N2) (le_max_right _ _)
    simp only [id] at a b
    omega
  have tDE : TukeyReduction domRel Eq := ⟨id, id, fun x y h => ⟨0, fun n _ => by rw [← h]; rfl⟩⟩
  have thE : thetaSurj Eq = Cardinal.continuum := by
    rw [theta_eq Eq ⟨_, univ_adequate_eq⟩]
    obtain ⟨⟨X0, h0, hc⟩, _⟩ := charNum_spec Eq ⟨_, univ_adequate_eq⟩
    have : X0 = Set.univ := Set.eq_univ_of_forall fun x => by
      obtain ⟨y, hy, rfl⟩ := h0 x; exact hy
    rw [← hc, this, mk_univ, mk_baire]
  refine ⟨part1, fun S hX => ⟨theta_eq S hX, thetaInj_eq S hX⟩, ?_, thE, tUD, tDE, no_countable, ?_,
    (part1 _ _ tUD).2 ⟨_, univD⟩, thE ▸ (part1 _ _ tDE).2 ⟨_, univ_adequate_eq⟩⟩
  · have hT : IsAdequate (fun _ _ : Baire => True) ({fun _ => 0} : Set Baire) :=
      fun x => ⟨fun _ => 0, rfl, trivial⟩
    rw [theta_eq _ ⟨_, hT⟩]
    apply le_antisymm
    · have := (charNum_spec _ ⟨_, hT⟩).2 _ hT
      rwa [mk_singleton] at this
    · exact Cardinal.one_le_iff_ne_zero.mpr (charNum_ne_zero _ ⟨_, hT⟩)
  · rw [theta_eq _ ⟨_, univU⟩]
    obtain ⟨⟨X0, h0, hc⟩, _⟩ := charNum_spec _ ⟨_, univU⟩
    rw [← hc, aleph_one_le_iff]
    by_contra hle
    push Not at hle
    exact no_countable X0 h0 (le_aleph0_iff_set_countable.mp hle)
