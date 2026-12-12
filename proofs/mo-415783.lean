import OMAStatements.S_mo_415783

open OMA.S_mo_415783

namespace OMA.P_mo_415783

theorem inter_nonempty (X : NoethT1Space) {J : Type} (F : J → X.Carrier → Prop)
    (hc : ∀ j, X.IsClosed (F j)) (hn : ∀ j, ∃ x, F j x)
    (hd : ∀ j k, ∃ l, ∀ x, F l x → F j x ∧ F k x) :
    ∃ x, ∀ j, F j x := by
  classical
  by_cases h : Nonempty J
  · obtain ⟨j₀⟩ := h
    obtain ⟨M, ⟨j, rfl⟩, hm⟩ := X.noetherian (fun P => ∃ j, F j = P)
      ⟨F j₀, j₀, rfl⟩ (by rintro _ ⟨j, rfl⟩; exact hc j)
    obtain ⟨x, hx⟩ := hn j
    refine ⟨x, fun k => ?_⟩
    obtain ⟨l, hl⟩ := hd j k
    exact (hl x (hm (F l) ⟨l, rfl⟩ (fun y hy => (hl y hy).1) x hx)).2
  · obtain ⟨x⟩ := X.nonempty
    exact ⟨x, fun j => (h ⟨j⟩).elim⟩

structure Subsystem {I : DirectedPreorder} (S : ClosedContInvSystem I) where
  pred : ∀ i, (S.space i).Carrier → Prop
  closed : ∀ i, (S.space i).IsClosed (pred i)
  inhabited : ∀ i, ∃ x, pred i x
  stable : ∀ {i j} (h : I.le i j) x, pred j x → pred i (S.map h x)

theorem minimal {I : DirectedPreorder} (S : ClosedContInvSystem I) :
    ∃ A : Subsystem S, ∀ B : Subsystem S,
      (∀ i x, B.pred i x → A.pred i x) → ∀ i x, A.pred i x → B.pred i x := by
  apply exists_maximal_of_chains_bounded
    (r := fun A B : Subsystem S => ∀ i x, B.pred i x → A.pred i x)
  · intro c hc
    refine ⟨⟨fun i x => ∀ A ∈ c, A.pred i x, ?_, ?_, ?_⟩, fun A hA i x hx => hx A hA⟩
    · intro i
      have h := (S.space i).closed_sInter (fun P => ∃ A ∈ c, A.pred i = P)
        (by rintro _ ⟨A, _, rfl⟩; exact A.closed i)
      convert h using 1
      ext x
      exact ⟨fun hx _ ⟨A, hA, he⟩ => he ▸ hx A hA, fun hx A hA => hx _ ⟨A, hA, rfl⟩⟩
    · intro i
      obtain ⟨x, hx⟩ := inter_nonempty (S.space i) (fun A : c => A.val.pred i)
        (fun A => A.val.closed i) (fun A => A.val.inhabited i) (by
          intro A B
          by_cases he : A.val = B.val
          · exact ⟨A, fun x hx => ⟨hx, he ▸ hx⟩⟩
          · rcases hc A.property B.property he with h | h
            · exact ⟨B, fun x hx => ⟨h i x hx, hx⟩⟩
            · exact ⟨A, fun x hx => ⟨hx, h i x hx⟩⟩)
      exact ⟨x, fun A hA => hx ⟨A, hA⟩⟩
    · exact fun h x hx A hA => A.stable h x (hx A hA)
  · exact fun h₁ h₂ i x hx => h₁ i x (h₂ i x hx)

theorem shrink {I : DirectedPreorder} {S : ClosedContInvSystem I}
    (A : Subsystem S) (j : I.Idx) (C : ∀ k, (S.space k).Carrier → Prop)
    (hc : ∀ k, I.le j k → (S.space k).IsClosed (C k))
    (hn : ∀ k, I.le j k → ∃ x, C k x)
    (hs : ∀ k, I.le j k → ∀ x, C k x → A.pred k x)
    (ht : ∀ {k l} (h : I.le k l), I.le j k → ∀ x, C l x → C k (S.map h x)) :
    ∃ B : Subsystem S, (∀ i x, B.pred i x → A.pred i x) ∧
      ∀ i k (hi : I.le i k) (hj : I.le j k) x, B.pred i x → ∃ y, C k y ∧ S.map hi y = x := by
  let F (i : I.Idx) (k : {k : I.Idx // I.le i k ∧ I.le j k}) (x : (S.space i).Carrier) :=
    ∃ y, C k.val y ∧ S.map k.property.1 y = x
  refine ⟨⟨fun i x => ∀ k, F i k x, ?_, ?_, ?_⟩, ?_, fun i k hi hj x hx => hx ⟨k, hi, hj⟩⟩
  · intro i
    have h := (S.space i).closed_sInter (fun P => ∃ k, F i k = P)
      (by rintro P ⟨k, he⟩; rw [← he]; exact S.map_closed k.property.1 _ (hc _ k.property.2))
    convert h using 1
    ext x
    constructor
    · intro hx P hp
      obtain ⟨k, he⟩ := hp
      rw [← he]
      exact hx k
    · intro hx k
      exact hx (F i k) ⟨k, rfl⟩
  · intro i
    apply inter_nonempty (S.space i) (F i)
    · exact fun k => S.map_closed k.property.1 _ (hc _ k.property.2)
    · intro k
      obtain ⟨y, hy⟩ := hn _ k.property.2
      exact ⟨S.map k.property.1 y, y, hy, rfl⟩
    · intro k l
      obtain ⟨m, hk, hl⟩ := I.directed k.val l.val
      refine ⟨⟨m, I.le_trans k.property.1 hk, I.le_trans k.property.2 hk⟩, ?_⟩
      rintro x ⟨y, hy, he⟩
      exact ⟨⟨_, ht hk k.property.2 y hy, (S.map_comp k.property.1 hk y).trans he⟩,
        ⟨_, ht hl l.property.2 y hy, (S.map_comp l.property.1 hl y).trans he⟩⟩
  · intro i l hil x hx k
    obtain ⟨m, hk, hl⟩ := I.directed k.val l
    obtain ⟨y, hy, he⟩ := hx ⟨m, hl, I.le_trans k.property.2 hk⟩
    refine ⟨S.map hk y, ht hk k.property.2 y hy, ?_⟩
    rw [S.map_comp, ← he, S.map_comp]
  · intro i x hx
    obtain ⟨k, hi, hj⟩ := I.directed i j
    obtain ⟨y, hy, rfl⟩ := hx ⟨k, hi, hj⟩
    exact A.stable hi y (hs k hj y hy)

theorem limit (I : DirectedPreorder) (S : ClosedContInvSystem I) :
    ∃ A : Subsystem S,
      (∀ {i j} (h : I.le i j) y, A.pred i y → ∃ x, A.pred j x ∧ S.map h x = y) ∧
      (∀ i x y, A.pred i x → A.pred i y → x = y) ∧
      ∃ x, IsCompatibleSection S x := by
  obtain ⟨A, hmin⟩ := minimal S
  have surj : ∀ {i j} (h : I.le i j) y, A.pred i y → ∃ x, A.pred j x ∧ S.map h x = y := by
    intro i j h y hy
    obtain ⟨B, hBA, hB⟩ := shrink A j A.pred (fun k _ => A.closed k)
      (fun k _ => A.inhabited k) (fun _ _ _ hx => hx) (fun h _ => A.stable h)
    exact hB i j h (I.le_refl j) y (hmin B hBA i y hy)
  have uniq : ∀ i x y, A.pred i x → A.pred i y → x = y := by
    intro i x y hx hy
    let C k z := A.pred k z ∧ ∀ h : I.le i k, S.map h z = y
    obtain ⟨B, hBA, hB⟩ := shrink A i C (by
      intro k h
      have hc := (S.space k).closed_sInter
        (fun P => P = A.pred k ∨ P = fun z => S.map h z = y) (by
          rintro _ (rfl | rfl)
          · exact A.closed k
          · exact S.map_continuous h _ ((S.space i).closed_singleton y))
      convert hc using 1
      ext z
      exact ⟨fun hz _ hp => hp.elim (fun e => e.symm ▸ hz.1) (fun e => e.symm ▸ hz.2 h),
        fun hz => ⟨hz _ (Or.inl rfl), fun _ => hz _ (Or.inr rfl)⟩⟩) (by
      intro k h
      obtain ⟨z, hz, he⟩ := surj h y hy
      exact ⟨z, hz, fun _ => he⟩)
      (fun _ _ _ hz => hz.1) (by
        intro k l h hk z hz
        exact ⟨A.stable h z hz.1, fun h' => (S.map_comp h' h z).trans (hz.2 _)⟩)
    obtain ⟨z, hz, he⟩ := hB i i (I.le_refl i) (I.le_refl i) x (hmin B hBA i x hx)
    exact he.symm.trans (hz.2 (I.le_refl i))
  classical
  choose x hx using A.inhabited
  exact ⟨A, surj, uniq, x, fun h => uniq _ _ _ (A.stable h _ (hx _)) (hx _)⟩

structure PartialFib (T : TannakianNeutralityData) where
  sub : T.Obj → Prop
  valid : T.IsTannSubcat sub
  fib : T.Fib sub valid

def Extends {T : TannakianNeutralityData} (a b : PartialFib T) : Prop :=
  ∃ h : ∀ x, a.sub x → b.sub x, T.res a.valid b.valid h b.fib = a.fib

theorem extend (T : TannakianNeutralityData) (a : PartialFib T) (X : T.Obj) :
    ∃ ω' : T.Fib (T.adjoin a.sub X) (T.adjoin_subcat a.sub X a.valid),
      T.res a.valid (T.adjoin_subcat a.sub X a.valid) (T.le_adjoin a.sub X) ω' = a.fib := by
  obtain ⟨_, _, _, s, hs⟩ := limit _ (T.ext_system a.sub a.valid a.fib X)
  exact T.ext_glue a.sub a.valid a.fib X s hs

theorem global (T : TannakianNeutralityData) (a : PartialFib T) :
    ∃ ω : T.Fib (fun _ => True) T.univ_subcat,
      T.res a.valid T.univ_subcat (fun _ _ => trivial) ω = a.fib := by
  have ht : ∀ {b c d : PartialFib T}, Extends b c → Extends c d → Extends b d := by
    rintro b c d ⟨h, he⟩ ⟨k, ke⟩
    exact ⟨_, (T.res_comp b.valid c.valid d.valid h k d.fib).symm.trans
      ((congrArg (T.res b.valid c.valid h) ke).trans he)⟩
  have hr (b : PartialFib T) : Extends b b := ⟨_, T.res_refl b.valid b.fib⟩
  let D := { b : PartialFib T // Extends a b }
  letI : Nonempty D := ⟨⟨a, hr a⟩⟩
  obtain ⟨m, hm⟩ := exists_maximal_of_nonempty_chains_bounded
    (r := fun b c : D => Extends b.val c.val) (by
      intro c hc hn
      let f (j : c) := j.val.val
      have cmp (j k : c) : Extends (f j) (f k) ∨ Extends (f k) (f j) := by
        by_cases e : j.val = k.val
        · exact Or.inl (by obtain rfl : j = k := Subtype.ext e; exact hr (f j))
        · exact hc j.property k.property e
      obtain ⟨hu, ω, hω⟩ := T.chain_glue c (by obtain ⟨b, hb⟩ := hn; exact ⟨⟨b, hb⟩⟩)
        (fun j => (f j).sub) (fun j => (f j).valid) (fun j => (f j).fib)
        (by intro j k; rcases cmp j k with ⟨h, _⟩ | ⟨h, _⟩; exact Or.inl h; exact Or.inr h)
        (by
          intro j k h
          rcases cmp j k with ⟨_, he⟩ | ⟨g, ge⟩
          · exact he
          · rw [← ge, T.res_comp]
            exact T.res_refl _ _)
      let u : PartialFib T := ⟨_, hu, ω⟩
      have upper (j : c) : Extends (f j) u := ⟨_, hω j⟩
      obtain ⟨b, hb⟩ := hn
      exact ⟨⟨u, ht b.property (upper ⟨b, hb⟩)⟩, fun j hj => upper ⟨j, hj⟩⟩)
    (fun h k => ht h k)
  have all (X : T.Obj) : m.val.sub X := by
    obtain ⟨ω, hω⟩ := extend T m.val X
    let b : PartialFib T := ⟨_, T.adjoin_subcat _ _ m.val.valid, ω⟩
    have hab : Extends m.val b := ⟨_, hω⟩
    obtain ⟨h, _⟩ := hm ⟨b, ht m.property hab⟩ hab
    exact h X (T.mem_adjoin m.val.sub X)
  obtain he : m.val.sub = fun _ => True := funext fun X => propext ⟨fun _ => trivial, fun _ => all X⟩
  obtain ⟨⟨p, hp, ω⟩, ha⟩ := m
  change p = (fun _ => True) at he
  subst p
  exact ⟨ω, ha.choose_spec⟩

end OMA.P_mo_415783

open OMA.P_mo_415783

theorem OMA.solution : type_of% @OMA.S_mo_415783.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro I S
    obtain ⟨A, hs, hu, hx⟩ := limit I S
    exact ⟨⟨A.pred, A.closed, A.inhabited, A.stable, @hs, hu⟩, hx⟩
  · exact fun T α hα ω X => extend T ⟨α, hα, ω⟩ X
  · intro T
    refine ⟨fun α hα ω => global T ⟨α, hα, ω⟩, ?_⟩
    obtain ⟨ω⟩ := T.fingen_neutral T.base T.base_fingen
    obtain ⟨ω', _⟩ := global T ⟨T.base, T.fingen_subcat T.base T.base_fingen, ω⟩
    exact ⟨ω'⟩
  · rintro ⟨x, hx, hc⟩
    have he := hc (Nat.zero_le (x 0 + 1))
    have h := hx (x 0 + 1)
    rw [he] at h
    exact Nat.not_succ_le_self _ h
