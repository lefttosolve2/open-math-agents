import OMAStatements.S_mo_191545
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open OMA.S_mo_191545
open Cardinal
open scoped BigOperators

namespace OMA.P_mo_191545

lemma adeq_ne {S : Baire → Baire → Prop} {X : Set Baire}
    (h : IsAdequate S X) : X.Nonempty := by
  obtain ⟨y, hy, _⟩ := h (fun _ => 0)
  exact ⟨y, hy⟩

lemma inj_iff (S : Baire → Baire → Prop) (k : Cardinal) :
    CardInjOnAdequate S k ↔ ∀ X, IsAdequate S X → k ≤ #X := by
  constructor
  · intro h X hx
    obtain ⟨f, hf⟩ := h X hx
    simpa only [mk_out] using mk_le_of_injective hf
  · intro h X hx
    have hk : #k.out ≤ #X := by simpa only [mk_out] using h X hx
    obtain ⟨e⟩ := (le_def _ _).mp hk
    exact ⟨e, e.injective⟩

lemma surj_le {S : Baire → Baire → Prop} {k : Cardinal}
    (h : CardSurjOnAdequate S k) {X : Set Baire} (hx : IsAdequate S X) : k ≤ #X := by
  obtain ⟨f, hf⟩ := h X hx
  simpa only [mk_out] using mk_le_of_surjective hf

lemma surj_of_le {S : Baire → Baire → Prop} {k : Cardinal} (hk : k ≠ 0)
    (h : ∀ X, IsAdequate S X → k ≤ #X) : CardSurjOnAdequate S k := by
  intro X hx
  letI := nonempty_out hk
  obtain ⟨f, hf⟩ := (inj_iff S k).mpr h X hx
  exact ⟨Function.invFun f, Function.invFun_surjective hf⟩

lemma char_spec (S : Baire → Baire → Prop) (h : ∃ X, IsAdequate S X) :
    thetaSurj S = charNum S ∧ thetaInj S = charNum S := by
  obtain ⟨X, hx⟩ := h
  have hn : {k : Cardinal | ∃ Y : Set Baire, IsAdequate S Y ∧ #Y = k}.Nonempty :=
    ⟨#X, X, hx, rfl⟩
  obtain ⟨Y, hy, he⟩ := csInf_mem hn
  change #Y = charNum S at he
  have hc : ∀ Z : Set Baire, IsAdequate S Z → charNum S ≤ #Z := by
    intro Z hz
    exact csInf_le' (show #Z ∈ {k : Cardinal | ∃ W : Set Baire, IsAdequate S W ∧ #W = k} from
      ⟨Z, hz, rfl⟩)
  have hpos : charNum S ≠ 0 := by
    rw [← he]
    exact mk_ne_zero_iff.mpr (adeq_ne hy).to_subtype
  have hs := surj_of_le hpos hc
  have hi := (inj_iff S (charNum S)).mpr hc
  have hbs : BddAbove {k : Cardinal | CardSurjOnAdequate S k} :=
    ⟨#Y, fun k hk => surj_le hk hy⟩
  have hbi : BddAbove {k : Cardinal | CardInjOnAdequate S k} :=
    ⟨#Y, fun k hk => (inj_iff S k).mp hk Y hy⟩
  constructor
  · apply le_antisymm
    · exact csSup_le' (fun k hk => he ▸ surj_le hk hy)
    · exact le_csSup hbs hs
  · apply le_antisymm
    · exact csSup_le' (fun k hk => he ▸ (inj_iff S k).mp hk Y hy)
    · exact le_csSup hbi hi

lemma tukey (S T : Baire → Baire → Prop) (h : TukeyReduction S T) :
    ∀ α : Type, SurjOnAdequate S α → SurjOnAdequate T α := by
  obtain ⟨m, p, hp⟩ := h
  intro α ha Y hy
  have hx : IsAdequate S (p '' Y) := by
    intro x
    obtain ⟨y, hmem, hr⟩ := hy (m x)
    exact ⟨p y, ⟨y, hmem, rfl⟩, hp x y hr⟩
  obtain ⟨f, hf⟩ := ha _ hx
  let g : Y → (p '' Y : Set Baire) := fun y => ⟨p y, ⟨y, y.property, rfl⟩⟩
  have hg : Function.Surjective g := by
    rintro ⟨z, y, hy', rfl⟩
    exact ⟨⟨y, hy'⟩, rfl⟩
  exact ⟨f ∘ g, hf.comp hg⟩

lemma mono (S T : Baire → Baire → Prop) (h : TukeyReduction S T)
    (ha : ∃ Y, IsAdequate T Y) : thetaSurj S ≤ thetaSurj T := by
  obtain ⟨Y, hy⟩ := ha
  have hb : BddAbove {k : Cardinal | CardSurjOnAdequate T k} :=
    ⟨#Y, fun k hk => surj_le hk hy⟩
  exact csSup_le_csSup' hb (fun k hk => tukey S T h k.out hk)

lemma eq_adeq : IsAdequate Eq Set.univ := fun x => ⟨x, Set.mem_univ _, rfl⟩

lemma true_theta : thetaSurj (fun _ _ => True) = 1 := by
  have hs : IsAdequate (fun _ _ => True) ({fun _ => 0} : Set Baire) :=
    fun _ => ⟨_, Set.mem_singleton _, trivial⟩
  apply le_antisymm
  · exact csSup_le' (fun k hk => by simpa only [mk_singleton] using surj_le hk hs)
  · have hb : BddAbove {k : Cardinal | CardSurjOnAdequate (fun _ _ => True) k} :=
      ⟨1, fun k hk => by simpa only [mk_singleton] using surj_le hk hs⟩
    apply le_csSup hb
    apply surj_of_le one_ne_zero
    intro X hx
    exact Cardinal.one_le_iff_ne_zero.mpr (mk_ne_zero_iff.mpr (adeq_ne hx).to_subtype)

lemma baire_card : #Baire = continuum := by
  simp [Baire, mk_arrow, mk_nat, aleph0_power_aleph0]

lemma eq_theta : thetaSurj Eq = continuum := by
  rw [(char_spec Eq ⟨Set.univ, eq_adeq⟩).1]
  apply le_antisymm
  · have h := csInf_le' (show #((Set.univ : Set Baire)) ∈
      {k : Cardinal | ∃ X : Set Baire, IsAdequate Eq X ∧ #X = k} from
        ⟨Set.univ, eq_adeq, rfl⟩)
    exact h.trans (by rw [← baire_card]; exact mk_set_le _)
  · apply le_csInf
    · exact ⟨#((Set.univ : Set Baire)), Set.univ, eq_adeq, rfl⟩
    · rintro k ⟨X, hx, rfl⟩
      rw [← baire_card]
      apply mk_le_of_surjective (f := fun x : X => x.val)
      intro x
      obtain ⟨y, hy, rfl⟩ := hx x
      exact ⟨⟨x, hy⟩, rfl⟩

lemma ud : TukeyReduction unboundedRel domRel := by
  refine ⟨fun x n => x n + 1, id, ?_⟩
  intro x y h h'
  obtain ⟨N, hN⟩ := h
  obtain ⟨M, hM⟩ := h'
  have h1 := hN (max N M) (le_max_left _ _)
  have h2 := hM (max N M) (le_max_right _ _)
  change x (max N M) + 1 ≤ y (max N M) at h1
  change y (max N M) ≤ x (max N M) at h2
  omega

lemma de : TukeyReduction domRel Eq := by
  refine ⟨id, id, ?_⟩
  intro x y h
  change x = y at h
  subst y
  exact ⟨0, fun _ _ => le_rfl⟩

lemma no_count (X : Set Baire) (h : IsAdequate unboundedRel X) : ¬ X.Countable := by
  intro hc
  obtain ⟨f, hf⟩ := hc.exists_surjective (adeq_ne h)
  let g : Baire := fun n => ∑ i ∈ Finset.range (n + 1), (f i).val n
  obtain ⟨y, hy, hr⟩ := h g
  obtain ⟨k, hk⟩ := hf ⟨y, hy⟩
  apply hr
  refine ⟨k, ?_⟩
  intro n hn
  have hle : (f k).val n ≤ g n :=
    Finset.single_le_sum (fun i _ => Nat.zero_le ((f i).val n))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  simpa only [hk] using hle

end OMA.P_mo_191545

open OMA.P_mo_191545

theorem OMA.solution : type_of% @OMA.S_mo_191545.main := by
  have hd : IsAdequate domRel Set.univ := fun x => ⟨x, Set.mem_univ _, 0, fun _ _ => le_rfl⟩
  have hu : IsAdequate unboundedRel Set.univ := by
    intro x
    refine ⟨fun n => x n + 1, Set.mem_univ _, ?_⟩
    rintro ⟨N, hN⟩
    have h := hN N le_rfl
    change x N + 1 ≤ x N at h
    omega
  refine ⟨fun S T h => ⟨tukey S T h, mono S T h⟩, char_spec, true_theta, eq_theta,
    ud, de, no_count, ?_, mono _ _ ud ⟨_, hd⟩, ?_⟩
  · rw [(char_spec _ ⟨_, hu⟩).1]
    apply le_csInf
    · exact ⟨#((Set.univ : Set Baire)), Set.univ, hu, rfl⟩
    · rintro k ⟨X, hx, rfl⟩
      exact aleph_one_le_iff.mpr (lt_of_not_ge (fun h => no_count X hx (le_aleph0_iff_set_countable.mp h)))
  · rw [← eq_theta]
    exact mono _ _ de ⟨_, eq_adeq⟩
