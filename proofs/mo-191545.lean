import OMAStatements.S_mo_191545

namespace OMA.S_mo_191545

open Cardinal

private lemma adequate_nonempty {S : Baire → Baire → Prop} {X : Set Baire}
    (hX : IsAdequate S X) : X.Nonempty := by
  obtain ⟨y, hy, _⟩ := hX (fun _ => 0)
  exact ⟨y, hy⟩

private lemma adequate_one_le_mk {S : Baire → Baire → Prop} {X : Set Baire}
    (hX : IsAdequate S X) : (1 : Cardinal.{0}) ≤ #X := by
  have : Nonempty X := (adequate_nonempty hX).to_subtype
  exact Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero X)

private lemma tukey_surj_mono {S T : Baire → Baire → Prop} (hST : TukeyReduction S T)
    (α : Type) (hS : SurjOnAdequate S α) : SurjOnAdequate T α := by
  obtain ⟨φMinus, φPlus, hφ⟩ := hST
  intro Y hY
  have hImg : IsAdequate S (φPlus '' Y) := by
    intro x
    obtain ⟨y, hy, hTxy⟩ := hY (φMinus x)
    exact ⟨φPlus y, ⟨y, hy, rfl⟩, hφ x y hTxy⟩
  obtain ⟨f, hf⟩ := hS (φPlus '' Y) hImg
  refine ⟨fun y => f ⟨φPlus y.1, ⟨y.1, y.2, rfl⟩⟩, ?_⟩
  intro a
  obtain ⟨⟨z, y, hy, rfl⟩, hfz⟩ := hf a
  exact ⟨⟨y, hy⟩, hfz⟩

private lemma cardSurj_le_mk {S : Baire → Baire → Prop} {κ : Cardinal.{0}} {X : Set Baire}
    (hκ : CardSurjOnAdequate S κ) (hX : IsAdequate S X) : κ ≤ #X := by
  obtain ⟨f, hf⟩ := hκ X hX
  simpa [Cardinal.mk_out] using Cardinal.mk_le_of_surjective hf

private lemma cardInj_le_mk {S : Baire → Baire → Prop} {κ : Cardinal.{0}} {X : Set Baire}
    (hκ : CardInjOnAdequate S κ) (hX : IsAdequate S X) : κ ≤ #X := by
  obtain ⟨f, hf⟩ := hκ X hX
  simpa [Cardinal.mk_out] using Cardinal.mk_le_of_injective hf

private lemma cardSurj_of_one_le_le_mk {S : Baire → Baire → Prop} {κ : Cardinal.{0}}
    (h1 : 1 ≤ κ) (hle : ∀ X : Set Baire, IsAdequate S X → κ ≤ #X) :
    CardSurjOnAdequate S κ := by
  intro X hX
  have hκne : κ ≠ 0 := Cardinal.one_le_iff_ne_zero.mp h1
  have hmkne : #(κ.out) ≠ 0 := by
    rwa [Cardinal.mk_out]
  have : Nonempty κ.out := Cardinal.mk_ne_zero_iff.mp hmkne
  have hle' : #(κ.out) ≤ #X := by
    simpa [Cardinal.mk_out] using hle X hX
  obtain ⟨⟨i, hi⟩⟩ := (Cardinal.le_def _ _).mp hle'
  exact ⟨Function.invFun i, Function.invFun_surjective hi⟩

private lemma cardInj_of_le_mk {S : Baire → Baire → Prop} {κ : Cardinal.{0}}
    (hle : ∀ X : Set Baire, IsAdequate S X → κ ≤ #X) :
    CardInjOnAdequate S κ := by
  intro X hX
  have hle' : #(κ.out) ≤ #X := by
    simpa [Cardinal.mk_out] using hle X hX
  obtain ⟨⟨i, hi⟩⟩ := (Cardinal.le_def _ _).mp hle'
  exact ⟨i, hi⟩

private lemma charNum_attained {S : Baire → Baire → Prop} (hS : ∃ X, IsAdequate S X) :
    ∃ X : Set Baire, IsAdequate S X ∧ #X = charNum S := by
  have hne : { κ : Cardinal.{0} | ∃ X : Set Baire, IsAdequate S X ∧ #X = κ }.Nonempty := by
    obtain ⟨X, hX⟩ := hS
    exact ⟨#X, X, hX, rfl⟩
  exact csInf_mem hne

private lemma charNum_le_mk {S : Baire → Baire → Prop} {X : Set Baire} (hX : IsAdequate S X) :
    charNum S ≤ #X :=
  csInf_le (OrderBot.bddBelow _) ⟨X, hX, rfl⟩

private lemma one_le_charNum {S : Baire → Baire → Prop} (hS : ∃ X, IsAdequate S X) :
    1 ≤ charNum S := by
  obtain ⟨X, hX, hmk⟩ := charNum_attained hS
  rw [← hmk]
  exact adequate_one_le_mk hX

private lemma thetaSurj_eq_charNum {S : Baire → Baire → Prop} (hS : ∃ X, IsAdequate S X) :
    thetaSurj S = charNum S := by
  obtain ⟨X₀, hX₀, hmk₀⟩ := charNum_attained hS
  have hmem : charNum S ∈ { κ : Cardinal.{0} | CardSurjOnAdequate S κ } :=
    cardSurj_of_one_le_le_mk (one_le_charNum hS) (fun X hX => charNum_le_mk hX)
  have hbdd : BddAbove { κ : Cardinal.{0} | CardSurjOnAdequate S κ } := by
    refine ⟨charNum S, ?_⟩
    intro κ hκ
    rw [← hmk₀]
    exact cardSurj_le_mk hκ hX₀
  exact le_antisymm (csSup_le ⟨charNum S, hmem⟩ (fun κ hκ => by
    rw [← hmk₀]
    exact cardSurj_le_mk hκ hX₀)) (le_csSup hbdd hmem)

private lemma thetaInj_eq_charNum {S : Baire → Baire → Prop} (hS : ∃ X, IsAdequate S X) :
    thetaInj S = charNum S := by
  obtain ⟨X₀, hX₀, hmk₀⟩ := charNum_attained hS
  have hmem : charNum S ∈ { κ : Cardinal.{0} | CardInjOnAdequate S κ } :=
    cardInj_of_le_mk (fun X hX => charNum_le_mk hX)
  have hbdd : BddAbove { κ : Cardinal.{0} | CardInjOnAdequate S κ } := by
    refine ⟨charNum S, ?_⟩
    intro κ hκ
    rw [← hmk₀]
    exact cardInj_le_mk hκ hX₀
  exact le_antisymm (csSup_le ⟨charNum S, hmem⟩ (fun κ hκ => by
    rw [← hmk₀]
    exact cardInj_le_mk hκ hX₀)) (le_csSup hbdd hmem)

private lemma tukey_thetaSurj_mono {S T : Baire → Baire → Prop} (hST : TukeyReduction S T)
    (hT : ∃ Y, IsAdequate T Y) : thetaSurj S ≤ thetaSurj T := by
  obtain ⟨Y, hY⟩ := hT
  obtain ⟨φMinus, φPlus, hφ⟩ := hST
  have hS : ∃ X, IsAdequate S X := by
    refine ⟨φPlus '' Y, ?_⟩
    intro x
    obtain ⟨y, hy, hTxy⟩ := hY (φMinus x)
    exact ⟨φPlus y, ⟨y, hy, rfl⟩, hφ x y hTxy⟩
  have hsub : { κ : Cardinal.{0} | CardSurjOnAdequate S κ } ⊆
      { κ : Cardinal.{0} | CardSurjOnAdequate T κ } := by
    intro κ hκ
    exact tukey_surj_mono ⟨φMinus, φPlus, hφ⟩ κ.out hκ
  have hneS : { κ : Cardinal.{0} | CardSurjOnAdequate S κ }.Nonempty := by
    refine ⟨charNum S, cardSurj_of_one_le_le_mk (one_le_charNum hS) (fun X hX => charNum_le_mk hX)⟩
  have hbddT : BddAbove { κ : Cardinal.{0} | CardSurjOnAdequate T κ } := by
    refine ⟨#Y, ?_⟩
    intro κ hκ
    exact cardSurj_le_mk hκ hY
  exact csSup_le_csSup hbddT hneS hsub

private lemma thetaSurj_true : thetaSurj (fun _ _ => True) = 1 := by
  have hAd : IsAdequate (fun _ _ => True) ({(fun _ => 0 : Baire)} : Set Baire) := by
    intro _
    exact ⟨fun _ => 0, rfl, trivial⟩
  rw [thetaSurj_eq_charNum ⟨_, hAd⟩]
  refine le_antisymm ?_ (one_le_charNum ⟨_, hAd⟩)
  calc
    charNum (fun _ _ => True) ≤ #({(fun _ => 0 : Baire)} : Set Baire) := charNum_le_mk hAd
    _ = 1 := Cardinal.mk_singleton _

private lemma mk_baire_eq_continuum : #Baire = Cardinal.continuum := by
  change #(ℕ → ℕ) = Cardinal.continuum
  rw [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.lift_aleph0]
  exact Cardinal.aleph0_power_aleph0

private lemma thetaSurj_eq : thetaSurj Eq = Cardinal.continuum := by
  have hUniv : IsAdequate Eq (Set.univ : Set Baire) := by
    intro x
    exact ⟨x, Set.mem_univ x, rfl⟩
  rw [thetaSurj_eq_charNum ⟨Set.univ, hUniv⟩]
  refine le_antisymm ?_ ?_
  · calc
      charNum Eq ≤ #(Set.univ : Set Baire) := charNum_le_mk hUniv
      _ = #Baire := Cardinal.mk_univ
      _ = Cardinal.continuum := mk_baire_eq_continuum
  · obtain ⟨X, hX, hmk⟩ := charNum_attained ⟨Set.univ, hUniv⟩
    have hXuniv : X = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      obtain ⟨y, hy, rfl⟩ := hX x
      exact hy
    rw [← hmk, hXuniv, Cardinal.mk_univ, mk_baire_eq_continuum]

private lemma tukey_unbounded_dom : TukeyReduction unboundedRel domRel := by
  refine ⟨fun f n => f n + 1, id, ?_⟩
  intro f g hdom hgf
  obtain ⟨N, hN⟩ := hdom
  obtain ⟨M, hM⟩ := hgf
  have h1 : f (max N M) + 1 ≤ g (max N M) := hN (max N M) (le_max_left N M)
  have h2 : g (max N M) ≤ f (max N M) := hM (max N M) (le_max_right N M)
  omega

private lemma tukey_dom_eq : TukeyReduction domRel Eq := by
  refine ⟨id, id, ?_⟩
  intro f g hfg
  subst hfg
  exact ⟨0, fun _ _ => le_rfl⟩

private def prefixMax (e : ℕ → Baire) : ℕ → ℕ → ℕ
  | 0, m => e 0 m
  | k + 1, m => max (prefixMax e k m) (e (k + 1) m)

private lemma le_prefixMax (e : ℕ → Baire) : ∀ {k n : ℕ} (m : ℕ), k ≤ n → e k m ≤ prefixMax e n m := by
  intro k n m hkn
  induction n with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero hkn
    subst hk
    exact le_rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hkn with rfl | hlt
    · exact le_max_right _ _
    · exact le_trans (ih (Nat.lt_succ_iff.mp hlt)) (le_max_left _ _)

private lemma not_countable_of_adequate_unbounded {X : Set Baire}
    (hX : IsAdequate unboundedRel X) : ¬ X.Countable := by
  intro hc
  obtain ⟨e, he⟩ := (Set.countable_iff_exists_surjective (adequate_nonempty hX)).mp hc
  let d : Baire := fun n => prefixMax (fun k => (e k).1) n n + 1
  obtain ⟨y, hy, hdy⟩ := hX d
  obtain ⟨k, hk⟩ := he ⟨y, hy⟩
  apply hdy
  refine ⟨k, fun n hn => ?_⟩
  have hye : y = (e k).1 := by
    have := congrArg Subtype.val hk
    exact this.symm
  rw [hye]
  have hle : (e k).1 n ≤ prefixMax (fun j => (e j).1) n n :=
    le_prefixMax (fun j => (e j).1) n hn
  exact Nat.le_trans hle (Nat.le_succ _)

private lemma exists_adequate_unbounded : ∃ X : Set Baire, IsAdequate unboundedRel X := by
  refine ⟨Set.univ, ?_⟩
  intro f
  refine ⟨fun n => f n + 1, Set.mem_univ _, ?_⟩
  rintro ⟨N, hN⟩
  have h : f N + 1 ≤ f N := hN N le_rfl
  omega

private lemma exists_adequate_dom : ∃ X : Set Baire, IsAdequate domRel X := by
  refine ⟨Set.univ, ?_⟩
  intro f
  exact ⟨f, Set.mem_univ f, ⟨0, fun _ _ => le_rfl⟩⟩

private lemma exists_adequate_eq : ∃ X : Set Baire, IsAdequate Eq X := by
  refine ⟨Set.univ, ?_⟩
  intro f
  exact ⟨f, Set.mem_univ f, rfl⟩

private lemma aleph_one_le_thetaSurj_unbounded :
    Cardinal.aleph 1 ≤ thetaSurj unboundedRel := by
  rw [thetaSurj_eq_charNum exists_adequate_unbounded]
  obtain ⟨X, hX, hmk⟩ := charNum_attained exists_adequate_unbounded
  rw [← hmk]
  have hnc : ¬ X.Countable := not_countable_of_adequate_unbounded hX
  have hlt : ℵ₀ < #X := by
    rw [lt_iff_not_ge]
    intro hle
    exact hnc (Cardinal.le_aleph0_iff_set_countable.mp hle)
  have hsucc : Order.succ ℵ₀ ≤ #X := Order.succ_le_of_lt hlt
  have haleph1 : Cardinal.aleph 1 = Order.succ ℵ₀ := by
    rw [← zero_add (1 : Ordinal), ← Cardinal.succ_aleph 0, Cardinal.aleph_zero]
  rw [haleph1]
  exact hsucc

end OMA.S_mo_191545

open OMA.S_mo_191545 in
theorem OMA.solution : type_of% @OMA.S_mo_191545.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro S T hST
    exact ⟨tukey_surj_mono hST, tukey_thetaSurj_mono hST⟩
  · intro S hS
    exact ⟨thetaSurj_eq_charNum hS, thetaInj_eq_charNum hS⟩
  · refine ⟨thetaSurj_true, thetaSurj_eq, tukey_unbounded_dom, tukey_dom_eq,
      fun _ hX => not_countable_of_adequate_unbounded hX,
      aleph_one_le_thetaSurj_unbounded,
      tukey_thetaSurj_mono tukey_unbounded_dom exists_adequate_dom, ?_⟩
    calc
      thetaSurj domRel ≤ thetaSurj Eq := tukey_thetaSurj_mono tukey_dom_eq exists_adequate_eq
      _ = Cardinal.continuum := thetaSurj_eq
