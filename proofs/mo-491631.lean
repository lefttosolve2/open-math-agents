import OMAStatements.S_mo_491631

open OMA.S_mo_491631

private lemma condition_le_empty {I V : Type} (p : Condition I V) :
    p ≤ (empty : Condition I V) := by
  intro i v h
  simp [empty] at h

private def pointCondition {B : Type} (b : B) : Condition ℕ B where
  value i := if i = 0 then some b else none
  finite := by
    refine Set.Finite.subset (Set.finite_singleton (0 : ℕ)) ?_
    intro i hi
    by_cases h0 : i = 0
    · exact h0
    · have hnone : (if i = 0 then some b else none) = none := by simp [h0]
      exact False.elim (hi hnone)

private lemma pointCondition_zero {B : Type} (b : B) :
    (pointCondition b).value 0 = some b := by
  simp [pointCondition]

private lemma exists_none_of_finite {I V : Type} [Infinite I]
    (q : Condition I V) : ∃ i, q.value i = none := by
  by_contra h
  push_neg at h
  have hset : {i | q.value i ≠ none} = Set.univ := by
    ext i
    simp [h i]
  have huniv : (Set.univ : Set I).Finite := hset ▸ q.finite
  exact Set.infinite_univ huniv

private lemma seq_le_of_le {I V : Type} (p : ℕ → Condition I V)
    (hp : ∀ n, p (n + 1) ≤ p n) :
    ∀ {m n : ℕ}, m ≤ n → p n ≤ p m := by
  intro m n hmn
  induction hmn with
  | refl => exact le_refl _
  | step h ih => exact le_trans (hp _) ih

private lemma collapse_claim : CollapseClaim := by
  classical
  intro A B _ ι b hb Γ hDense hDec0
  let t : Condition ℕ B := pointCondition b
  refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact pointCondition_zero b
  · exact condition_le_empty t
  · intro D hD
    rcases hDense D hD (empty : Condition ℕ A) with ⟨p, hpD, _⟩
    refine ⟨p, hpD, ?_⟩
    exact ⟨includeValues ι p, condition_le_empty _, le_refl _⟩
  · intro hwm
    rcases hwm (Decides 0) hDec0 with ⟨p, hpD, hcomp⟩
    cases hval : p.value 0 with
    | none => exact (hpD hval).elim
    | some a =>
        rcases hcomp with ⟨r, hrt, hrj⟩
        have hrb : r.value 0 = some b := hrt 0 b (pointCondition_zero b)
        have hri : r.value 0 = some (ι a) := by
          apply hrj 0 (ι a)
          simp [includeValues, hval]
        rw [hrb] at hri
        have hb_eq : b = ι a := Option.some.inj hri
        exact (hb a) hb_eq.symm
  · intro Δ H hHgen htH
    constructor
    · intro hGgen
      rcases hGgen.2.2.2 (Decides 0) hDec0 with ⟨p, hpD, hpPre⟩
      cases hval : p.value 0 with
      | none => exact (hpD hval).elim
      | some a =>
          have hval' : (includeValues ι p).value 0 = some (ι a) := by
            simp [includeValues, hval]
          rcases hHgen.2.2.1 hpPre htH with ⟨r, _, hr_incl, hr_t⟩
          have hri : r.value 0 = some (ι a) := hr_incl 0 (ι a) hval'
          have hrb : r.value 0 = some b := hr_t 0 b (pointCondition_zero b)
          rw [hrb] at hri
          have hb_eq : b = ι a := Option.some.inj hri
          exact (hb a) hb_eq.symm
    · rintro ⟨G, hGgen, hmap⟩
      rcases hGgen.2.2.2 (Decides 0) hDec0 with ⟨p, hpD, hpG⟩
      have hpPre : includeValues ι p ∈ H := hmap hpG
      cases hval : p.value 0 with
      | none => exact (hpD hval).elim
      | some a =>
          have hval' : (includeValues ι p).value 0 = some (ι a) := by
            simp [includeValues, hval]
          rcases hHgen.2.2.1 hpPre htH with ⟨r, _, hr_incl, hr_t⟩
          have hri : r.value 0 = some (ι a) := hr_incl 0 (ι a) hval'
          have hrb : r.value 0 = some b := hr_t 0 b (pointCondition_zero b)
          rw [hrb] at hri
          have hb_eq : b = ι a := Option.some.inj hri
          exact (hb a) hb_eq.symm
  · intro E hE
    let p : ℕ → Condition ℕ B := fun n =>
      Nat.rec t (fun k pk => Classical.choose (hE k pk)) n
    have hp0 : p 0 = t := rfl
    have hpsucc : ∀ n, p (n + 1) ∈ E n ∧ p (n + 1) ≤ p n := by
      intro n
      exact Classical.choose_spec (hE n (p n))
    let H : Set (Condition ℕ B) := {q | ∃ n, p n ≤ q}
    have htH : t ∈ H := ⟨0, le_refl t⟩
    have hnon : H.Nonempty := ⟨t, htH⟩
    have hup : ∀ ⦃q r : Condition ℕ B⦄, q ∈ H → q ≤ r → r ∈ H := by
      intro q r hq hqr
      rcases hq with ⟨n, hn⟩
      exact ⟨n, le_trans hn hqr⟩
    have hmono : ∀ {m n : ℕ}, m ≤ n → p n ≤ p m :=
      seq_le_of_le p (fun n => (hpsucc n).2)
    have hdir : ∀ ⦃q r : Condition ℕ B⦄, q ∈ H → r ∈ H →
        ∃ s ∈ H, s ≤ q ∧ s ≤ r := by
      intro q r hq hr
      rcases hq with ⟨m, hm⟩
      rcases hr with ⟨n, hn⟩
      refine ⟨p (max m n), ⟨max m n, le_refl _⟩,
        le_trans (hmono (Nat.le_max_left _ _)) hm,
        le_trans (hmono (Nat.le_max_right _ _)) hn⟩
    have hmeet : ∀ D ∈ Set.range E, (D ∩ H).Nonempty := by
      intro D hD
      rcases hD with ⟨n, rfl⟩
      exact ⟨p (n + 1), ⟨(hpsucc n).1, ⟨n + 1, le_refl _⟩⟩⟩
    exact ⟨H, ⟨hnon, hup, hdir, hmeet⟩, htH⟩

private lemma repaired_claim : RepairedClaim := by
  classical
  intro P Q _ _ hPnon j Γ Δ q H hj hcompat hdir hhered htrans hHgen hqH
  have hHcomp : ∀ {a b : Q}, a ∈ H → b ∈ H → Compatible a b := by
    intro a b ha hb
    rcases hHgen.2.2.1 ha hb with ⟨c, _, hca, hcb⟩
    exact ⟨c, hca, hcb⟩
  have hHup : ∀ ⦃a b : Q⦄, a ∈ H → a ≤ b → b ∈ H := hHgen.2.1
  have hHmeet : ∀ D ∈ Δ, (D ∩ H).Nonempty := hHgen.2.2.2
  constructor
  · intro D hD r
    by_cases hrc : Compatible r q
    · rcases hrc with ⟨t, htr, htq⟩
      rcases hhered t htq D hD with ⟨p, hpD, hcomp⟩
      rcases hcomp with ⟨u, hut, huj⟩
      exact ⟨u, Or.inr ⟨p, hpD, huj⟩, le_trans hut htr⟩
    · exact ⟨r, Or.inl hrc, le_refl r⟩
  · let G : Set P := j ⁻¹' H
    have hnonempty : G.Nonempty := by
      rcases hPnon with ⟨p0⟩
      have hDΓ : DirectednessTest p0 p0 ∈ Γ := hdir p0 p0
      have hTΔ : TransferTest j q (DirectednessTest p0 p0) ∈ Δ := htrans _ hDΓ
      rcases hHmeet _ hTΔ with ⟨r, hrT, hrH⟩
      have hcompRQ : Compatible r q := hHcomp hrH hqH
      rcases hrT with hnc | ⟨p, hpD, hrp⟩
      · exact False.elim (hnc hcompRQ)
      · exact ⟨p, hHup hrH hrp⟩
    have hup : ∀ ⦃p r : P⦄, p ∈ G → p ≤ r → r ∈ G := by
      intro p r hpG hpr
      exact hHup hpG (hj hpr)
    have hdirG : ∀ ⦃p r : P⦄, p ∈ G → r ∈ G → ∃ s ∈ G, s ≤ p ∧ s ≤ r := by
      intro p r hpG hrG
      have hDΓ : DirectednessTest p r ∈ Γ := hdir p r
      have hTΔ : TransferTest j q (DirectednessTest p r) ∈ Δ := htrans _ hDΓ
      rcases hHmeet _ hTΔ with ⟨u, huT, huH⟩
      have hcompUQ : Compatible u q := hHcomp huH hqH
      rcases huT with hnc | ⟨s, hsD, hus⟩
      · exact False.elim (hnc hcompUQ)
      · have hsG : s ∈ G := hHup huH hus
        rcases hsD with hns | hns | ⟨hsp, hsr⟩
        · exact False.elim (hns (hcompat s p (hHcomp hsG hpG)))
        · exact False.elim (hns (hcompat s r (hHcomp hsG hrG)))
        · exact ⟨s, hsG, hsp, hsr⟩
    have hmeet : ∀ D ∈ Γ, (D ∩ G).Nonempty := by
      intro D hD
      have hTΔ : TransferTest j q D ∈ Δ := htrans _ hD
      rcases hHmeet _ hTΔ with ⟨u, huT, huH⟩
      have hcompUQ : Compatible u q := hHcomp huH hqH
      rcases huT with hnc | ⟨p, hpD, hup⟩
      · exact False.elim (hnc hcompUQ)
      · exact ⟨p, hpD, hHup huH hup⟩
    exact ⟨hnonempty, hup, hdirG, hmeet⟩

private lemma cohen_claim : CohenClaim := by
  classical
  intro I J _ _ Γ Δ hDense hDec hTrans
  constructor
  · intro q
    constructor
    · intro r _ D hD
      rcases hDense D hD r.1 with ⟨p, hpD, hpr⟩
      refine ⟨p, hpD, (p, r.2), ⟨hpr, le_refl _⟩, ?_⟩
      exact ⟨le_refl _, condition_le_empty _⟩
    · intro hs
      rcases exists_none_of_finite q.1 with ⟨i, hi⟩
      rcases hs (Decides i) (hDec i) with ⟨p, hpD, hqp⟩
      have hfst : q.1 ≤ p := hqp.1
      cases hv : p.value i with
      | none => exact hpD hv
      | some v =>
          have hqv : q.1.value i = some v := hfst i v hv
          rw [hi] at hqv
          cases hqv
  · intro H hHgen
    have hHup : ∀ ⦃a b : Condition I Bool × Condition J Bool⦄, a ∈ H → a ≤ b → b ∈ H := hHgen.2.1
    have hHdir : ∀ ⦃a b : Condition I Bool × Condition J Bool⦄, a ∈ H → b ∈ H → ∃ c ∈ H, c ≤ a ∧ c ≤ b := hHgen.2.2.1
    have hHmeet : ∀ D ∈ Δ, (D ∩ H).Nonempty := hHgen.2.2.2
    let G : Set (Condition I Bool) := (cohenMap (J := J)) ⁻¹' H
    have hnon : G.Nonempty := by
      rcases hHgen.1 with ⟨h, hh⟩
      refine ⟨h.1, ?_⟩
      show cohenMap (J := J) h.1 ∈ H
      exact hHup hh ⟨le_refl _, condition_le_empty h.2⟩
    have hup : ∀ ⦃p r : Condition I Bool⦄, p ∈ G → p ≤ r → r ∈ G := by
      intro p r hpG hpr
      show cohenMap (J := J) r ∈ H
      exact hHup hpG ⟨hpr, le_refl _⟩
    have hdir : ∀ ⦃p r : Condition I Bool⦄, p ∈ G → r ∈ G →
        ∃ s ∈ G, s ≤ p ∧ s ≤ r := by
      intro p r hpG hrG
      rcases hHdir hpG hrG with ⟨u, huH, hup, hur⟩
      refine ⟨u.1, ?_, hup.1, hur.1⟩
      show cohenMap (J := J) u.1 ∈ H
      exact hHup huH ⟨le_refl _, condition_le_empty u.2⟩
    have hmeet : ∀ D ∈ Γ, (D ∩ G).Nonempty := by
      intro D hD
      rcases hHmeet (Prod.fst ⁻¹' D) (hTrans D hD) with ⟨r, hrD, hrH⟩
      refine ⟨r.1, hrD, ?_⟩
      show cohenMap (J := J) r.1 ∈ H
      exact hHup hrH ⟨le_refl _, condition_le_empty r.2⟩
    exact ⟨⟨hnon, hup, hdir, hmeet⟩, fun p hpG => hpG⟩

private lemma lifting_claim : LiftingClaim := by
  classical
  intro P Q NameM NameN Mext Next Formula M N j jName G H
    eqFormula negFormula genericM genericN
    heqM heqN hnegM hnegN htruthM htruthN hforces hmap hgeneric
  have hjeq : ∀ σ τ : NameM, M.eval σ = M.eval τ →
      N.eval (jName σ) = N.eval (jName τ) := by
    intro σ τ hστ
    have hv : (M.eval ∘ ![σ, τ]) 0 = (M.eval ∘ ![σ, τ]) 1 := by
      simpa using hστ
    have hMholds : M.holds 2 eqFormula (M.eval ∘ ![σ, τ]) :=
      (heqM (M.eval ∘ ![σ, τ])).2 hv
    rcases (htruthM 2 eqFormula ![σ, τ]).1 hMholds with ⟨p, hpG, hforceM⟩
    have hforceN : N.forces 2 eqFormula (jName ∘ ![σ, τ]) (j p) :=
      (hforces 2 eqFormula ![σ, τ] p).1 hforceM
    have hpH : j p ∈ H := hmap hpG
    have hNholds : N.holds 2 eqFormula (N.eval ∘ (jName ∘ ![σ, τ])) :=
      (htruthN 2 eqFormula (jName ∘ ![σ, τ])).2 ⟨j p, hpH, hforceN⟩
    have hEq : (N.eval ∘ (jName ∘ ![σ, τ])) 0 = (N.eval ∘ (jName ∘ ![σ, τ])) 1 :=
      (heqN (N.eval ∘ (jName ∘ ![σ, τ]))).1 hNholds
    simpa using hEq
  let k : Mext → Next := fun x => N.eval (jName (Classical.choose (M.onto x)))
  have hk : ∀ σ : NameM, k (M.eval σ) = N.eval (jName σ) := by
    intro σ
    exact hjeq _ σ (Classical.choose_spec (M.onto (M.eval σ)))
  have hforward : ∀ (n : ℕ) (φ : Formula n) (v : Fin n → Mext),
      M.holds n φ v → N.holds n φ (k ∘ v) := by
    intro n φ v hM
    let σ : Fin n → NameM := fun i => Classical.choose (M.onto (v i))
    have hσ : M.eval ∘ σ = v := funext fun i => Classical.choose_spec (M.onto (v i))
    have hk_eq : k ∘ v = N.eval ∘ (jName ∘ σ) := by
      funext i
      show k (v i) = N.eval (jName (σ i))
      rw [← congr_fun hσ i]
      show k (M.eval (σ i)) = N.eval (jName (σ i))
      exact hk (σ i)
    rw [hk_eq]
    have hM' : M.holds n φ (M.eval ∘ σ) := by rw [hσ]; exact hM
    rcases (htruthM n φ σ).1 hM' with ⟨p, hpG, hfp⟩
    have hfN : N.forces n φ (jName ∘ σ) (j p) := (hforces n φ σ p).1 hfp
    have hpN : j p ∈ H := hmap hpG
    exact (htruthN n φ (jName ∘ σ)).2 ⟨j p, hpN, hfN⟩
  refine ⟨k, hk, ?_, ?_⟩
  · rw [hk genericM, hgeneric]
  · intro n φ v
    constructor
    · exact hforward n φ v
    · intro hN
      by_contra hM
      have hneg : M.holds n (negFormula n φ) v := (hnegM n φ v).2 hM
      have hN' : N.holds n (negFormula n φ) (k ∘ v) :=
        hforward n (negFormula n φ) v hneg
      exact (hnegN n φ (k ∘ v)).1 hN' hN

theorem OMA.solution : type_of% @OMA.S_mo_491631.main :=
  ⟨collapse_claim, repaired_claim, cohen_claim, lifting_claim⟩
