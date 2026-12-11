import OMAStatements.S_mo_480631

namespace OMA.R_mo_480631_R1

open OMA.S_mo_480631

private abbrev Word (k : ℕ) := List (Fin k × Bool)

private def relators {k : ℕ} (R : List (Word k)) : Set (FreeGroup (Fin k)) :=
  FreeGroup.mk '' {r | r ∈ R}

/-- An unused generator can be sent to the generator of the infinite cyclic group while
all other generators go to the identity. -/
private theorem generators_used {k : ℕ} (R : List (Word k))
    [Finite (PresentedGroup (relators R))] (a : Fin k) :
    a ∈ R.flatten.map Prod.fst := by
  classical
  by_contra ha
  let f : Fin k → Multiplicative ℤ := fun x => if x = a then Multiplicative.ofAdd 1 else 1
  have hrel : ∀ r ∈ relators R, FreeGroup.lift f r = 1 := by
    rintro _ ⟨r, hr, rfl⟩
    rw [FreeGroup.lift_mk]
    have hp : ∀ b ∈ r, (if b.2 then f b.1 else (f b.1)⁻¹) = 1 := by
      intro b hb
      have hne : b.1 ≠ a := fun he => ha (List.mem_map.mpr ⟨b,
        List.mem_flatten.mpr ⟨r, hr, hb⟩, he⟩)
      simp [f, hne]
    have he : r.map (fun b => cond b.2 (f b.1) (f b.1)⁻¹) = r.map (fun _ => 1) :=
      List.map_congr_left (by simpa only [Bool.cond_eq_ite] using hp)
    rw [he]
    simp
  let g : PresentedGroup (relators R) →* Multiplicative ℤ := PresentedGroup.toGroup hrel
  have hg : g (PresentedGroup.of a) = Multiplicative.ofAdd 1 := by
    rw [PresentedGroup.toGroup.of]
    simp [f]
  have hinj : Function.Injective (fun t : ℕ => (PresentedGroup.of (rels := relators R) a) ^ t) := by
    intro i j hij
    have he := congrArg (fun x => Multiplicative.toAdd (g x)) hij
    simp only [map_pow, hg, Int.toAdd_pow] at he
    change (1 : ℤ) * i = (1 : ℤ) * j at he
    rw [one_mul, one_mul] at he
    exact_mod_cast he
  let _ : Finite ℕ := Finite.of_injective _ hinj
  exact not_finite ℕ

private theorem generator_count {k : ℕ} (R : List (Word k))
    [Finite (PresentedGroup (relators R))] : k ≤ (R.map List.length).sum := by
  classical
  let s := (R.flatten.map Prod.fst).toFinset
  have hs : s = Finset.univ := by
    ext a
    exact iff_of_true (List.mem_toFinset.mpr (generators_used R a)) (Finset.mem_univ a)
  have hc : s.card ≤ (R.flatten.map Prod.fst).length := List.toFinset_card_le _
  simpa only [hs, Finset.card_univ, Fintype.card_fin, List.length_map, List.length_flatten] using hc

private abbrev BoundedWord (k n : ℕ) := Σ m : Fin (n + 1), Fin m.val → Fin k × Bool

private def wordOf {k n : ℕ} (w : BoundedWord k n) : Word k := List.ofFn w.2

private abbrev BoundedRelators (n : ℕ) := Σ k : Fin (n + 1), Set (BoundedWord k.val n)

private noncomputable def cardinalOf {n : ℕ} (c : BoundedRelators n) : ℕ :=
  Nat.card (PresentedGroup ((fun w => FreeGroup.mk (wordOf w)) '' c.2))

/-- For a fixed length bound every finite group counted by the question comes from a finite
alphabet and a subset of the finite set of words of bounded length. -/
private theorem finite_orders (n : ℕ) : (orders n).Finite := by
  apply (Set.finite_range (cardinalOf (n := n))).subset
  rintro d ⟨k, R, hsum, hfin, rfl⟩
  let _ : Finite (PresentedGroup (relators R)) := hfin
  have hk : k ≤ n := (generator_count R).trans hsum
  let S : Set (BoundedWord k n) := {w | wordOf w ∈ R}
  have heq : (fun w => FreeGroup.mk (wordOf w)) '' S = relators R := by
    ext g
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨wordOf w, hw, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      have hlen : r.length ≤ n :=
        (List.single_le_sum (fun _ _ => Nat.zero_le _) r.length (List.mem_map_of_mem hr)).trans hsum
      let w : BoundedWord k n := ⟨⟨r.length, Nat.lt_succ_of_le hlen⟩, r.get⟩
      have hw : wordOf w = r := List.ofFn_get r
      exact ⟨w, by change wordOf w ∈ R; rwa [hw], congrArg FreeGroup.mk hw⟩
  refine ⟨⟨⟨k, Nat.lt_succ_of_le hk⟩, S⟩, ?_⟩
  exact congrArg (fun rs => Nat.card (PresentedGroup rs)) heq

private theorem orders_nonempty (n : ℕ) : (orders n).Nonempty := by
  let R : List (Word 0) := []
  let p := PresentedGroup.mk (relators R)
  have hfin : Finite (PresentedGroup (relators R)) :=
    Finite.of_surjective p (PresentedGroup.mk_surjective _)
  exact ⟨_, 0, R, Nat.zero_le n, hfin, rfl⟩

private def value {k : ℕ} (R : List (Word k)) (w : Word k) : PresentedGroup (relators R) :=
  PresentedGroup.mk _ (FreeGroup.mk w)

/-- Representatives containing the identity and closed under left multiplication by every
signed generator cover the group. A finite model can witness separation. -/
private def orderCertificate {k : ℕ} (R : List (Word k)) (d : ℕ) : Prop :=
  ∃ t : Fin d → Word k,
    (∃ i, value R (t i) = 1) ∧
    (∀ (a : Fin k × Bool) i, ∃ j, value R (a :: t i) = value R (t j)) ∧
    (∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (g : Fin k → Q),
      (∀ r ∈ R, FreeGroup.lift g (FreeGroup.mk r) = 1) ∧
      Function.Injective (fun i => FreeGroup.lift g (FreeGroup.mk (t i))))

private theorem certificate_iff {k : ℕ} (R : List (Word k)) (d : ℕ) :
    orderCertificate R d ↔
      Finite (PresentedGroup (relators R)) ∧ Nat.card (PresentedGroup (relators R)) = d := by
  constructor
  · rintro ⟨t, ⟨i, hi⟩, hstep, Q, _, _, g, hrel, hinj⟩
    have hrel' : ∀ r ∈ relators R, FreeGroup.lift g r = 1 := by
      rintro _ ⟨r, hr, rfl⟩
      exact hrel r hr
    let φ := PresentedGroup.toGroup hrel'
    have hmul (a : Fin k × Bool) (w : Word k) : value R (a :: w) = value R [a] * value R w := by
      simp only [value, ← map_mul, FreeGroup.mul_mk, List.singleton_append]
    have hcover (w : Word k) : ∃ j, value R (t j) = value R w := by
      induction w with
      | nil => exact ⟨i, hi⟩
      | cons a w ih =>
        obtain ⟨j, hj⟩ := ih
        obtain ⟨l, hl⟩ := hstep a j
        exact ⟨l, by rw [← hl, hmul a (t j), hj, ← hmul a w]⟩
    have hsurj : Function.Surjective (fun i => value R (t i)) := by
      intro x
      obtain ⟨y, rfl⟩ := PresentedGroup.mk_surjective (relators R) x
      obtain ⟨w, rfl⟩ := Quot.exists_rep y
      exact hcover w
    let e := Equiv.ofBijective (fun i => value R (t i))
      ⟨fun _ _ h => hinj (congrArg φ h), hsurj⟩
    exact ⟨Finite.of_surjective _ hsurj, by rw [← Nat.card_congr e, Nat.card_fin]⟩
  · rintro ⟨hfin, hcard⟩
    let _ := hfin
    let e : Fin d ≃ PresentedGroup (relators R) :=
      (finCongr hcard.symm).trans (Finite.equivFin _).symm
    have hsurj : Function.Surjective (value R) := by
      intro g
      obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective (relators R) g
      obtain ⟨w, rfl⟩ := Quot.exists_rep x
      exact ⟨w, rfl⟩
    choose t ht using fun i : Fin d => hsurj (e i)
    obtain ⟨i, hi⟩ := e.surjective 1
    have hlift : (FreeGroup.lift (PresentedGroup.of (rels := relators R)) :
        FreeGroup (Fin k) →* PresentedGroup (relators R)) = PresentedGroup.mk (relators R) :=
      FreeGroup.ext_hom _ _ (fun a => FreeGroup.lift_apply_of)
    refine ⟨t, ⟨i, (ht i).trans hi⟩, ?_, _, inferInstance, hfin, PresentedGroup.of, ?_, ?_⟩
    · intro a j
      obtain ⟨l, hl⟩ := e.surjective (value R (a :: t j))
      exact ⟨l, hl.symm.trans (ht l).symm⟩
    · intro r hr
      rw [hlift]
      exact PresentedGroup.one_of_mem ⟨r, hr, rfl⟩
    · rw [hlift]
      change Function.Injective (fun i => value R (t i))
      simpa only [ht] using e.injective

private def aboveCertificate (p : ℕ × ℕ) : Prop :=
  ∃ k ≤ p.1, ∃ (R : List (Word k)) (d : ℕ),
    (R.map List.length).sum ≤ p.1 ∧ p.2 < d ∧ orderCertificate R d

private def upperCut (p : ℕ × ℕ) : Prop := ∀ d ∈ orders p.1, d ≤ p.2

private theorem certificate_compl (p : ℕ × ℕ) : aboveCertificate p ↔ ¬ upperCut p := by
  classical
  constructor
  · rintro ⟨k, _, R, d, hlen, hlt, hc⟩ hup
    obtain ⟨hfin, hcard⟩ := (certificate_iff R d).mp hc
    exact (not_le_of_gt hlt) (hup d ⟨k, R, hlen, hfin, hcard⟩)
  · intro h
    obtain ⟨d, hd, hlt⟩ : ∃ d, d ∈ orders p.1 ∧ p.2 < d := by
      simpa [upperCut, not_le] using h
    obtain ⟨k, R, hlen, hfin, hcard⟩ := hd
    let _ : Finite (PresentedGroup (relators R)) := hfin
    exact ⟨k, (generator_count R).trans hlen, R, d, hlen, hlt,
      (certificate_iff R d).mpr ⟨hfin, hcard⟩⟩

/-- Enumerate certificates for orders above a cutoff. Each certificate uses a bounded
presentation, finitely many representative equalities and a separating finite model. -/
def H1 : Prop := REPred aboveCertificate

/-- Semidecide uniform upper cutoffs for orders of finite groups within a length budget. -/
def H2 : Prop := REPred upperCut

theorem main : H1 → H2 → type_of% @OMA.S_mo_480631.main := by
  intro hl hu
  classical
  have hdec : ComputablePred upperCut :=
    ComputablePred.computable_iff_re_compl_re'.mpr ⟨hu, REPred.of_eq hl certificate_compl⟩
  have hex (n : ℕ) : ∃ b, upperCut (n, b) := (finite_orders n).bddAbove
  refine ⟨fun n => Nat.find (hex n), Computable.find hdec hex, ?_⟩
  intro n
  obtain ⟨d, hd, hmax⟩ := (finite_orders n).bddAbove.exists_isGreatest_of_nonempty (orders_nonempty n)
  have hle : Nat.find (hex n) ≤ d := Nat.find_min' _ (fun _ hr => hmax hr)
  have hge : d ≤ Nat.find (hex n) := Nat.find_spec (hex n) d hd
  change IsGreatest (orders n) (Nat.find (hex n))
  rw [le_antisymm hle hge]
  exact ⟨hd, hmax⟩

end OMA.R_mo_480631_R1
