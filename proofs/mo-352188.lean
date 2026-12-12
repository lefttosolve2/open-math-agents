import OMAStatements.S_mo_352188
import Mathlib

/-!
Key lemma `Q`: if all transition maps are surjective, every element at level `n` lifts to the
inverse limit (induction on `n`, shifting the system by one; at level `0` build the sequence
by choice). For cofinal filtrations, an element of the limit is represented up to any finite
level by a single ring element (`Rep`), which lets us define the comparison maps level by
level through `Quot.lift` and check that they are mutually inverse. Part 4 is a diagram chase.
-/

open OMA.S_mo_352188 in
theorem OMA.solution : type_of% @OMA.S_mo_352188.main := by
  have Q : ∀ n : ℕ, ∀ S : InvSystem, (∀ n y, ∃ z : S.obj (n + 1), S.trans n z = y) →
      ∀ y : S.obj n, ∃ x : InvLimit S, x.1 n = y := by
    intro n
    induction n with
    | zero =>
      intro S h y
      choose c hc using h
      exact ⟨⟨fun n => Nat.rec (motive := fun n => S.obj n) y (fun n prev => c n prev) n,
        fun n => hc n _⟩, rfl⟩
    | succ n ih =>
      intro S h y
      obtain ⟨x', hx'⟩ := ih ⟨fun k => S.obj (k + 1), fun k => S.trans (k + 1)⟩
        (fun k y => h (k + 1) y) y
      refine ⟨⟨fun k => match k with
        | 0 => S.trans 0 (x'.1 0)
        | k + 1 => x'.1 k, fun k => ?_⟩, hx'⟩
      cases k with
      | zero => rfl
      | succ k => exact x'.2 k
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro R _ M I hcof
    obtain ⟨hMI, hIM⟩ := hcof
    have Rep : ∀ (F : IdealFiltration R) (x : InvLimit (filtrInvSystem F)) (K : ℕ),
        ∃ r : R, ∀ j, j ≤ K → x.1 j = toQuot (F.ideal j) r := by
      intro F x K
      obtain ⟨r, hr⟩ : ∃ r : R, toQuot (F.ideal K) r = x.1 K := Quot.exists_rep (x.1 K)
      refine ⟨r, ?_⟩
      have key : ∀ d j, j + d = K → x.1 j = toQuot (F.ideal j) r := by
        intro d
        induction d with
        | zero =>
          intro j hj
          have hjK : j = K := by omega
          rw [hjK]
          exact hr.symm
        | succ d ih =>
          intro j hj
          have h1 := ih (j + 1) (by omega)
          have h2 := x.2 j
          rw [h1] at h2
          exact h2.symm
      intro j hj
      exact key (K - j) j (by omega)
    have Tr : ∀ (F G : IdealFiltration R),
        (∀ n, ∃ k, ∀ x, (F.ideal k).mem x → (G.ideal n).mem x) →
        ∃ (kk : ℕ → ℕ) (tr : InvLimit (filtrInvSystem F) → InvLimit (filtrInvSystem G)),
          ∀ x n r, x.1 (kk n) = toQuot (F.ideal (kk n)) r →
            (tr x).1 n = toQuot (G.ideal n) r := by
      intro F G hFG
      choose kk hkk using hFG
      obtain ⟨lev, hlev⟩ : ∃ lev : ∀ n, RingQuot (F.ideal (kk n)) → RingQuot (G.ideal n),
          ∀ n r, lev n (toQuot (F.ideal (kk n)) r) = toQuot (G.ideal n) r :=
        ⟨fun n => Quot.lift (r := idealRel (F.ideal (kk n))) (toQuot (G.ideal n))
          (fun a b h => Quot.sound (r := idealRel (G.ideal n)) (hkk n (a - b) h)),
          fun n r => rfl⟩
      have coh : ∀ (x : InvLimit (filtrInvSystem F)) (n : ℕ),
          filtrTrans G n (lev (n + 1) (x.1 (kk (n + 1)))) = lev n (x.1 (kk n)) := by
        intro x n
        obtain ⟨r, hr⟩ := Rep F x (max (kk n) (kk (n + 1)))
        rw [hr _ (le_max_right _ _), hr _ (le_max_left _ _), hlev, hlev]
        rfl
      refine ⟨kk, fun x => ⟨fun n => lev n (x.1 (kk n)), coh x⟩, fun x n r h => ?_⟩
      show lev n (x.1 (kk n)) = _
      rw [h, hlev]
    obtain ⟨kMI, toI, hToI⟩ := Tr M I hMI
    obtain ⟨kIM, toM, hToM⟩ := Tr I M hIM
    refine ⟨toI, toM, ?_, ?_⟩
    · intro x
      apply Subtype.ext
      funext n
      obtain ⟨r, hr⟩ := Rep M x (max n (kMI (kIM n)))
      have h1 : (toI x).1 (kIM n) = toQuot (I.ideal (kIM n)) r :=
        hToI x (kIM n) r (hr _ (le_max_right _ _))
      rw [hToM (toI x) n r h1, hr n (le_max_left _ _)]
    · intro y
      apply Subtype.ext
      funext n
      obtain ⟨r, hr⟩ := Rep I y (max n (kIM (kMI n)))
      have h1 : (toM y).1 (kMI n) = toQuot (M.ideal (kMI n)) r :=
        hToM y (kMI n) r (hr _ (le_max_right _ _))
      rw [hToI (toM y) n r h1, hr n (le_max_left _ _)]
  · intro S
    constructor
    · intro h n y
      obtain ⟨x, hx⟩ := h n y
      exact ⟨x.1 (n + 1), (x.2 n).trans hx⟩
    · intro h n y
      obtain ⟨x, hx⟩ := Q n S h y
      exact ⟨x, hx⟩
  · intro h
    obtain ⟨x, hx⟩ := h true
    have h2 : (false : Bool) = x.1 0 := x.2 0
    exact Bool.false_ne_true (h2.trans hx)
  · intro A _ M S Φ hsurj htrans n y
    obtain ⟨Y, hY⟩ := Q n S htrans y
    obtain ⟨x, hx⟩ := hsurj Y
    exact ⟨x.1 n, (congrArg (fun z : InvLimit S => z.1 n) hx).trans hY⟩
  · intro KA A1 A0 KH H1 H0 _ _ _ _ _ _ iA qA iH qH a b c hqA hb hqH hbi hcq
    refine ⟨?_, ?_⟩
    · intro hqAs hex has hcs h
      obtain ⟨y, hy⟩ := hcs (qH h)
      obtain ⟨x, hx⟩ := hqAs y
      have h1 : qH (h - b x) = 0 := by
        rw [hqH, ← hcq, hx, hy, sub_self]
      obtain ⟨k, hk⟩ := hex _ h1
      obtain ⟨x', hx'⟩ := has k
      have hb0 : b 0 = 0 := by
        have h0 := hb 0 0
        rw [sub_self, sub_self] at h0
        exact h0
      refine ⟨x - (0 - iA x'), ?_⟩
      rw [hb, hb, hb0, hbi, hx', hk]
      abel
    · intro hexA hinj hqi hbs hker k
      obtain ⟨x, hx⟩ := hbs (iH k)
      have h1 : c (qA x) = 0 := by
        rw [hcq, hx, hqi]
      obtain ⟨x0, hx0, hx0'⟩ := hker _ h1
      have h2 : qA (x - x0) = 0 := by
        rw [hqA, hx0', sub_self]
      obtain ⟨k', hk'⟩ := hexA _ h2
      refine ⟨k', hinj _ _ ?_⟩
      rw [← hbi, hk', hb, hx, hx0, sub_zero]
