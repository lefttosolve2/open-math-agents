import OMAStatements.S_mo_81523

/-!
Source: https://mathoverflow.net/questions/81523
Credit: @kent234535

The flow condition is equivalent to processing the original stocks and arrival
buffers arc by arc. Conservation and removal bound the reachable states.
The finite backward layers stabilize in at most as many steps as there are
states. The first layer containing a position gives its optimal move count.
The complement gives an avoiding invariant for the opponent.
-/

namespace OMA.S_mo_81523

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

@[simp] theorem decode_encode (a b : ℕ) (x : Raw V) (hx : Budget a b x) :
    decode (encode a b x hx) = x := by
  rcases x with ⟨⟨p, r⟩, t⟩
  rfl

theorem source_sweep (p : ℕ) (f : V → ℕ) :
    (∑ v, f v) ≤ p ↔
      ∀ A : Finset V, ∀ v ∉ A, f v ≤ p - ∑ t ∈ A, f t := by
  constructor
  · intro h A v hv
    have hle : ∑ t ∈ insert v A, f t ≤ ∑ t, f t :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert hv] at hle
    omega
  · intro h
    suffices hsum : ∀ A : Finset V, ∑ v ∈ A, f v ≤ p by exact hsum univ
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | @insert v A hv ih =>
      rw [sum_insert hv]
      have hv' := h A v hv
      omega

theorem legal_iff_source_scan (G : SimpleGraph V) (cap : V → V → WithTop ℕ)
    (p : Position V) (f : Flow V) :
    Legal G cap p f ↔
      (∀ u v, ¬ G.Adj u v → f u v = 0) ∧
      (∀ u v, (f u v : WithTop ℕ) ≤ cap u v) ∧
      (∀ u, ∀ A : Finset V, ∀ v ∉ A, f u v ≤ p u - ∑ t ∈ A, f u t) ∧
      ∃ u v, 0 < f u v := by
  simp only [Legal, outgoing, source_sweep]

theorem sweep_update (p : ℕ) (f : V → ℕ) (A : Finset V) (v : V) (hv : v ∉ A) :
    p - (∑ t ∈ A, f t) - f v = p - (∑ t ∈ insert v A, f t) ∧
    (∑ t ∈ A, f t) + f v = ∑ t ∈ insert v A, f t := by
  rw [sum_insert hv]
  omega

private theorem total_moved (p : Position V) (f : Flow V)
    (h : ∀ u, outgoing f u ≤ p u) : total (moved p f) = total p := by
  have hs : ∑ v, outgoing f v = ∑ v, incoming f v := by
    unfold outgoing incoming
    exact sum_comm
  unfold total moved
  rw [sum_add_distrib, ← hs, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => Nat.sub_add_cancel (h v)

private theorem capture_le (beats : ℕ → ℕ → Bool) (x : Raw V) (v : V) :
    capture beats x v ≤ x.1.2 v := by
  unfold capture
  split <;> omega

private theorem capture_total_le (beats : ℕ → ℕ → Bool) (x : Raw V) :
    total (capture beats x) ≤ total x.1.2 :=
  sum_le_sum fun v _ => capture_le beats x v

private theorem after_budget {a b : ℕ} {x : Raw V} (hx : Budget a b x)
    (beats : ℕ → ℕ → Bool) (f : Flow V) (h : ∀ u, outgoing f u ≤ available beats x u) :
    Budget a b (after beats x f) := by
  cases hturn : x.2
  · simp [after, available, hturn] at h ⊢
    exact ⟨hx.1, (total_moved _ _ h).le.trans ((capture_total_le _ _).trans hx.2)⟩
  · simp [after, available, hturn] at h ⊢
    exact ⟨(total_moved _ _ h).le.trans hx.1, (capture_total_le _ _).trans hx.2⟩

private theorem legal_arc_le {G : SimpleGraph V} {cap : V → V → WithTop ℕ}
    {p : Position V} {f : Flow V} (h : Legal G cap p f) (u v : V) : f u v ≤ p u :=
  (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v)).trans (h.2.2.1 u)

private theorem lookup_tableOf {a b : ℕ} (beats : ℕ → ℕ → Bool)
    (s : Fin (a+1)) (r : Fin (b+1)) :
    lookup (tableOf beats a b) s.val r.val = beats s.val r.val := by
  simp [lookup, tableOf, s.isLt, r.isLt]

private theorem capture_tableOf {a b : ℕ} (beats : ℕ → ℕ → Bool)
    (x : State V a b) :
    capture (lookup (tableOf beats a b)) (decode x) = capture beats (decode x) := by
  funext v
  simp only [capture, decode, lookup_tableOf]
  rfl

private theorem finiteFinish_iff {a b : ℕ} (beats : ℕ → ℕ → Bool)
    (x : State V a b) :
    finiteFinish (tableOf beats a b) x = true ↔ eliminated beats (decode x) := by
  simp only [finiteFinish, eliminated, capture, tableOf, decode]
  constructor
  · intro h v
    have hd : ∀ t : V, beats (x.1.1 t).val (x.1.2 t).val = true ∨
        (x.1.2 t).val = 0 := of_decide_eq_true h
    rcases hd v with h' | h'
    · simp [h']
    · simp [h']
  · intro h
    apply decide_eq_true
    intro v
    by_cases h' : beats (x.1.1 v).val (x.1.2 v).val = true
    · exact Or.inl h'
    · exact Or.inr (by simpa [h'] using h v)

private theorem available_le {a b : ℕ} (beats : ℕ → ℕ → Bool)
    (x : State V a b) (u : V) : available beats (decode x) u ≤ a+b := by
  cases ht : x.2
  · have h := capture_le beats (decode x) u
    have h' := (x.1.2 u).isLt
    simp [available, decode, ht] at h ⊢
    omega
  · have h := (x.1.1 u).isLt
    simp [available, decode, ht]
    omega

private theorem finiteNext_iff {a b : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (cap : V → V → WithTop ℕ) (beats : ℕ → ℕ → Bool) (x y : State V a b) :
    finiteNext G cap (tableOf beats a b) x y = true ↔
      Next G cap beats (decode x) (decode y) := by
  have hav : available (lookup (tableOf beats a b)) (decode x) = available beats (decode x) := by
    simp [available, capture_tableOf]
  have haft (f : Flow V) :
      after (lookup (tableOf beats a b)) (decode x) f = after beats (decode x) f := by
    simp [after, capture_tableOf]
  simp only [finiteNext, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  rw [← Bool.not_eq_true, finiteFinish_iff]
  simp only [hav, haft, flowLegal, Legal, decide_eq_true_eq, Next]
  constructor
  · rintro ⟨h, f, hf⟩
    exact ⟨h, fun u v => (f u v).val, hf⟩
  · rintro ⟨h, f, hf, hy⟩
    let k : V → V → Fin (a+b+1) := fun u v =>
      ⟨f u v, Nat.lt_succ_of_le ((legal_arc_le hf u v).trans (available_le beats x u))⟩
    exact ⟨h, k, hf, hy⟩

private theorem within_step_bound {a b : ℕ} (G : SimpleGraph V)
    (cap : V → V → WithTop ℕ) (beats : ℕ → ℕ → Bool)
    {x y : Raw V} (hx : Budget a b x) (hxy : Next G cap beats x y) :
    Budget a b y := by
  obtain ⟨_, f, hf, rfl⟩ := hxy
  exact after_budget hx beats f hf.2.2.1

private theorem finiteWithin_raw {a b : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (cap : V → V → WithTop ℕ) (beats : ℕ → ℕ → Bool) :
    ∀ n (x : State V a b), Budget a b (decode x) →
      (finiteWithin (finiteFinish (tableOf beats a b)) (finiteNext G cap (tableOf beats a b))
        Prod.snd n x = true ↔ WinsWithin G cap beats n (decode x)) := by
  intro n
  induction n with
  | zero =>
    intro x _
    exact finiteFinish_iff beats x
  | succ n ih =>
    intro x hx
    have hbudget (y : Raw V) (h : Next G cap beats (decode x) y) : Budget a b y :=
      within_step_bound G cap beats hx h
    have hex : (∃ y : State V a b, finiteNext G cap (tableOf beats a b) x y = true) ↔
        ∃ y, Next G cap beats (decode x) y := by
      simp only [finiteNext_iff]
      constructor
      · rintro ⟨y, hy⟩
        exact ⟨decode y, hy⟩
      · rintro ⟨y, hy⟩
        exact ⟨encode a b y (hbudget y hy), by simpa using hy⟩
    have he : (∃ y : State V a b, finiteNext G cap (tableOf beats a b) x y = true ∧
        finiteWithin (finiteFinish (tableOf beats a b)) (finiteNext G cap (tableOf beats a b))
          Prod.snd n y = true) ↔
        ∃ y, Next G cap beats (decode x) y ∧ WinsWithin G cap beats n y := by
      constructor
      · rintro ⟨y, hxy, hy⟩
        have hh := (finiteNext_iff G cap beats x y).mp hxy
        exact ⟨decode y, hh, (ih y (hbudget _ hh)).mp hy⟩
      · rintro ⟨y, hxy, hy⟩
        let z := encode a b y (hbudget y hxy)
        have hz : decode z = y := decode_encode _ _ _ _
        have hzB : Budget a b (decode z) := hz.symm ▸ hbudget y hxy
        refine ⟨z, (finiteNext_iff G cap beats x z).mpr (by rwa [hz]), (ih z hzB).mpr ?_⟩
        rwa [hz]
    have hall : (∀ y : State V a b, finiteNext G cap (tableOf beats a b) x y = true →
        finiteWithin (finiteFinish (tableOf beats a b)) (finiteNext G cap (tableOf beats a b))
          Prod.snd n y = true) ↔
        ∀ y, Next G cap beats (decode x) y → WinsWithin G cap beats n y := by
      constructor
      · intro h y hxy
        let z := encode a b y (hbudget y hxy)
        have hz : decode z = y := decode_encode _ _ _ _
        have hzB : Budget a b (decode z) := hz.symm ▸ hbudget y hxy
        have hstep := h z ((finiteNext_iff G cap beats x z).mpr (by rwa [hz]))
        exact hz ▸ (ih z hzB).mp hstep
      · intro h y hy
        have hh := (finiteNext_iff G cap beats x y).mp hy
        exact (ih y (hbudget _ hh)).mpr (h _ hh)
    have hturn : (decode x).2 = x.2 := rfl
    cases ht : x.2 <;>
      simp only [finiteWithin, Within, hturn, ht, Bool.false_eq_true, if_true, if_false,
        Bool.or_eq_true, decide_eq_true_eq, finiteFinish_iff, he, hall, hex]

private theorem within_step_mono {X : Type} (finish : X → Prop)
    (next : X → X → Prop) (first : X → Bool) :
    ∀ n x, Within finish next first n x → Within finish next first (n+1) x := by
  intro n
  induction n with
  | zero => intro x h; exact Or.inl h
  | succ n ih =>
    intro x h
    cases ht : first x
    · simp only [Within, ht, Bool.false_eq_true, if_false] at h ⊢
      rcases h with h | ⟨he, ht⟩
      · exact Or.inl h
      · exact Or.inr ⟨he, fun y h => ih y (ht y h)⟩
    · simp only [Within, ht, if_true] at h ⊢
      rcases h with h | ⟨y, hy, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨y, hy, ih y h⟩

private theorem finiteWithin_correct {X : Type} [Fintype X] (finish : X → Bool)
    (next : X → X → Bool) (first : X → Bool) (n : ℕ) (x : X) :
    finiteWithin finish next first n x = true ↔
      Within (fun y => finish y = true) (fun y z => next y z = true) first n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    cases ht : first x <;>
      simp [finiteWithin, Within, ht, ih]

private theorem stabilize {X : Type} [Fintype X] (finish : X → Bool)
    (next : X → X → Bool) (first : X → Bool) (x : X) (t : ℕ) :
    finiteWithin finish next first t x = true →
    finiteWithin finish next first (Fintype.card X) x = true := by
  classical
  let m := Fintype.card X
  let w := Within (fun y => finish y = true) (fun y z => next y z = true) first
  let layer : ℕ → Finset X := fun n => univ.filter (w n)
  have hm (n : ℕ) : layer n ⊆ layer (n+1) := by
    intro y hy
    have hy' : w n y := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨mem_univ _, within_step_mono _ _ _ n y hy'⟩
  have hstable : ∃ i ≤ m, layer i = layer (i+1) := by
    by_contra! h
    have hmore (i : ℕ) (hi : i ≤ m) : (layer i).card < (layer (i+1)).card :=
      card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hm i, h i hi⟩)
    have hcount (i : ℕ) (hi : i ≤ m+1) : i ≤ (layer i).card := by
      induction i with
      | zero => omega
      | succ i ih =>
        have h1 := hmore i (by omega)
        have h2 := ih (by omega)
        omega
    have h1 := hcount (m+1) (by omega)
    have h2 : (layer (m+1)).card ≤ m := card_le_univ _
    omega
  obtain ⟨i, hi, he⟩ := hstable
  have hsame (n : ℕ) (hn : i ≤ n) : ∀ y, w n y ↔ w (n+1) y := by
    induction n, hn using Nat.le_induction with
    | base =>
      intro y
      have hyy (j) : y ∈ layer j ↔ w j y := by simp [layer]
      rw [← hyy, ← hyy, he]
    | succ n hin ih =>
      intro y
      have hstep (j : ℕ) : w (j+1) y ↔ finish y = true ∨
          (if first y then ∃ z, next y z = true ∧ w j z
          else (∃ z, next y z = true) ∧ ∀ z, next y z = true → w j z) := Iff.rfl
      rw [hstep n, hstep (n+1)]
      simp only [ih]
  have hpush (n r : ℕ) (hnr : n ≤ r) (y : X) : w n y → w r y := by
    induction r, hnr using Nat.le_induction with
    | base => exact id
    | succ j hnj ih =>
      intro hy
      exact within_step_mono _ _ _ j y (ih hy)
  have hpull (n : ℕ) (hn : m ≤ n) : w n x → w m x := by
    induction n, hn using Nat.le_induction with
    | base => exact id
    | succ j hmj ih =>
      intro h
      exact ih ((hsame j (hi.trans hmj) x).mpr h)
  intro ht
  have h := (finiteWithin_correct finish next first t x).mp ht
  apply (finiteWithin_correct finish next first m x).mpr
  rcases le_total t m with htm | hmt
  · exact hpush t m htm x h
  · exact hpull t hmt h

private theorem least_spec (p : ℕ → Bool) (n : ℕ) :
    (∀ j, least p n = some j ↔ j ≤ n ∧ p j = true ∧ ∀ i < j, p i = false) ∧
    (least p n = none ↔ ∀ i ≤ n, p i = false) := by
  induction n with
  | zero =>
    cases h0 : p 0
    · constructor
      · intro j
        simp only [least, h0, Bool.false_eq_true, if_false, reduceCtorEq, false_iff]
        rintro ⟨hj, h, _⟩
        have hj' : j = 0 := by omega
        subst j
        simp [h0] at h
      · simp [least, h0, Nat.le_zero]
    · constructor
      · intro j
        constructor
        · intro h
          have hj : 0 = j := by simpa [least, h0] using h
          subst j
          simp [h0]
        · rintro ⟨hj, _, _⟩
          have hj' : j = 0 := by omega
          subst j
          simp [least, h0]
      · simp [least, h0, Nat.le_zero]
  | succ n ih =>
    cases hp : least p n with
    | some k =>
      obtain ⟨hkn, hpk, hkmin⟩ := (ih.1 k).mp hp
      constructor
      · intro j
        constructor
        · intro h
          have hj : k = j := by simpa [least, hp] using h
          subst j
          exact ⟨hkn.trans (Nat.le_succ _), hpk, hkmin⟩
        · rintro ⟨hjn, hpj, hjmin⟩
          have heq : k = j := by
            rcases lt_trichotomy k j with hlt | heq | hgt
            · have hf := hjmin k hlt
              simp [hpk] at hf
            · exact heq
            · have hf := hkmin j hgt
              simp [hpj] at hf
          simp [least, hp, heq]
      · constructor
        · simp [least, hp]
        · intro h
          have hf := h k (hkn.trans (Nat.le_succ _))
          simp [hpk] at hf
    | none =>
      have hnone := ih.2.mp hp
      cases hs : p (n+1)
      · have hfalse (i : ℕ) (hi : i ≤ n+1) : p i = false := by
          by_cases h : i ≤ n
          · exact hnone i h
          · have he : i = n+1 := by omega
            simpa [he] using hs
        constructor
        · intro j
          simp only [least, hp, hs, Bool.false_eq_true, if_false, reduceCtorEq, false_iff]
          rintro ⟨hj, h, _⟩
          have hf := hfalse j hj
          simp [h] at hf
        · constructor
          · intro _
            exact hfalse
          · intro _
            simp [least, hp, hs]
      · constructor
        · intro j
          constructor
          · intro h
            have hj : n+1 = j := by simpa [least, hp, hs] using h
            subst j
            exact ⟨le_rfl, hs, fun i hi => hnone i (by omega)⟩
          · rintro ⟨hj, hpj, _⟩
            have heq : j = n+1 := by
              by_contra h
              have hf := hnone j (by omega)
              simp [hpj] at hf
            simp [least, hp, hs, heq]
        · constructor
          · simp [least, hp, hs]
          · intro h
            have hf := h (n+1) (by omega)
            simp [hs] at hf

private theorem invariant_never {G : SimpleGraph V} {cap : V → V → WithTop ℕ}
    {beats : ℕ → ℕ → Bool} {x : Raw V} (h : EscapeInvariant G cap beats x) :
    ∀ t, ¬ WinsWithin G cap beats t x := by
  obtain ⟨safe, hx, hs⟩ := h
  suffices hn : ∀ t y, safe y → ¬ WinsWithin G cap beats t y from fun t => hn t x hx
  intro t
  induction t with
  | zero => intro y hy; exact (hs y hy).1
  | succ n ih =>
    intro y hy hw
    obtain ⟨hfinish, hsafe⟩ := hs y hy
    cases hturn : y.2
    · simp only [Within, Prod.snd, hturn, Bool.false_eq_true, if_false] at hw hsafe
      rcases hw with hf | ⟨he, hAll⟩
      · exact hfinish hf
      · rcases hsafe with hdead | ⟨z, hz, hzs⟩
        · exact hdead he
        · exact ih z hzs (hAll z hz)
    · simp only [Within, Prod.snd, hturn, if_true] at hw hsafe
      rcases hw with hf | ⟨z, hz, hzw⟩
      · exact hfinish hf
      · exact ih z (hsafe z hz) hzw

theorem exactComparison_spec (S R : ℕ → ℝ) (s r : ℕ) :
    exactComparison S R s r = true ↔ R r ≤ S s := by
  exact ⟨of_decide_eq_true, decide_eq_true⟩

end OMA.S_mo_81523

open Finset OMA.S_mo_81523

theorem OMA.solution : type_of% @OMA.S_mo_81523.main := by
  intro V _ _ G _ cap S R x
  let a := total x.1.1
  let b := total x.1.2
  have hx : Budget a b x := ⟨le_rfl, le_rfl⟩
  let y := encode a b x hx
  have hy : decode y = x := decode_encode _ _ _ _
  let beats := exactComparison S R
  let table := tableOf beats a b
  let p := fun t => finiteWithin (finiteFinish table) (finiteNext G cap table) Prod.snd t y
  let N := Fintype.card (State V a b)
  have hbudget : Budget a b (decode y) := hy.symm ▸ hx
  have hmatch (t : ℕ) : p t = true ↔ WinsWithin G cap beats t x := by
    have h := finiteWithin_raw G cap beats t y hbudget
    rw [hy] at h
    exact h
  have hfalse (t : ℕ) : p t = false ↔ ¬ WinsWithin G cap beats t x := by
    cases hp : p t
    · have hh := hmatch t
      simp [hp] at hh
      simp [hp, hh]
    · have hh := (hmatch t).mp hp
      simp [hp, hh]
  have hstable (t : ℕ) (ht : WinsWithin G cap beats t x) : WinsWithin G cap beats N x :=
    (hmatch N).mp (stabilize _ _ _ y t ((hmatch t).mpr ht))
  have hcut (z : Raw V) (hz : Budget a b z) (t : ℕ) (ht : WinsWithin G cap beats t z) :
      WinsWithin G cap beats N z := by
    let z' := encode a b z hz
    have hdec : decode z' = z := decode_encode _ _ _ _
    have hmatch' (i : ℕ) :
        finiteWithin (finiteFinish table) (finiteNext G cap table) Prod.snd i z' = true ↔
          WinsWithin G cap beats i z := by
      have hbz : Budget a b (decode z') := hdec.symm ▸ hz
      have h := finiteWithin_raw G cap beats i z' hbz
      rw [hdec] at h
      exact h
    exact (hmatch' N).mp (stabilize _ _ _ z' t ((hmatch' t).mpr ht))
  have hescape : (∀ t, ¬ WinsWithin G cap beats t x) ↔ EscapeInvariant G cap beats x := by
    constructor
    · intro h
      let safe : Raw V → Prop := fun z => Budget a b z ∧ ¬ WinsWithin G cap beats N z
      refine ⟨safe, ⟨hx, h N⟩, ?_⟩
      intro z hz
      have hfinish : ¬ eliminated beats z := fun h0 => hz.2 (hcut z hz.1 0 h0)
      have hstep : ¬ WinsWithin G cap beats (N+1) z := fun h1 => hz.2 (hcut z hz.1 _ h1)
      have hbudgetNext (w : Raw V) (hw : Next G cap beats z w) : Budget a b w :=
        within_step_bound G cap beats hz.1 hw
      refine ⟨hfinish, ?_⟩
      cases ht : z.2
      · simp only [ht, Bool.false_eq_true, if_false]
        by_cases he : ∃ w, Next G cap beats z w
        · right
          by_contra! hall
          apply hstep
          simp only [Within, Prod.snd, ht, Bool.false_eq_true, if_false]
          exact Or.inr ⟨he, fun w hw => by
            by_contra hn
            exact hall w hw ⟨hbudgetNext w hw, hn⟩⟩
        · exact Or.inl he
      · simp only [ht, if_true]
        intro w hw
        refine ⟨hbudgetNext w hw, fun hf => hstep ?_⟩
        simp only [Within, Prod.snd, ht, if_true]
        exact Or.inr ⟨w, hw, hf⟩
    · exact invariant_never
  change (∀ t, least p N = some t ↔
      WinsWithin G cap beats t x ∧ ∀ j < t, ¬ WinsWithin G cap beats j x) ∧
    (least p N = none ↔ EscapeInvariant G cap beats x)
  constructor
  · intro t
    rw [(least_spec p N).1 t, hmatch]
    simp only [hfalse]
    constructor
    · exact fun h => h.2
    · rintro ⟨h, hmin⟩
      have hn : t ≤ N := by
        by_contra! hl
        exact hmin N hl (hstable t h)
      exact ⟨hn, h, hmin⟩
  · rw [← hescape, (least_spec p N).2]
    simp only [hfalse]
    constructor
    · intro h t ht
      exact h N le_rfl (hstable t ht)
    · exact fun h t _ => h t
