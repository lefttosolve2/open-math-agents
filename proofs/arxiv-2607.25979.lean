import OMAStatements.S_arxiv_2607_25979

open Set Order Ordinal Cardinal

namespace OMA.S_arxiv_2607_25979

noncomputable section


private def next (a : CountableOrdinal) : CountableOrdinal :=
  ⟨succ a.val, (isSuccLimit_omega 1).succ_lt a.property⟩

private theorem lt_next (a : CountableOrdinal) : a < next a := lt_succ a.val

private instance : NoMaxOrder CountableOrdinal := ⟨fun a => ⟨next a, lt_next a⟩⟩

private def supNat (s : ℕ → CountableOrdinal) : CountableOrdinal :=
  ⟨⨆ n, (s n).val, Ordinal.iSup_lt_omega_one fun n => (s n).property⟩

private theorem supNat_lub (s : ℕ → CountableOrdinal) : IsLUB (range s) (supNat s) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact Ordinal.le_iSup (fun n => (s n).val) n
  · intro b hb
    exact Ordinal.iSup_le fun n => hb (mem_range_self n)

private theorem below_lub {S : Set CountableOrdinal} {a b : CountableOrdinal} (h : IsLUB S a) (hb : b < a) :
    ∃ x ∈ S, b < x := by
  by_contra! hn
  exact (not_le_of_gt hb) (h.2 hn)

private theorem segment_countable (a : CountableOrdinal) : Countable (Iio a) := by
  let f : Iio a → Iio a.val := fun b => ⟨b.val.val, b.property⟩
  have hf : Function.Injective f := by
    intro b c h
    exact Subtype.ext (Subtype.ext (congrArg (fun x : Iio a.val => x.val) h))
  have hcard : a.val.card ≤ ℵ₀ := by
    rw [← lt_succ_iff, Cardinal.succ_aleph0, ← Cardinal.lt_ord, Cardinal.ord_aleph]
    exact a.property
  have : Countable (Iio a.val) := by
    rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_Iio_ordinal, ← Cardinal.lift_aleph0.{1, 0}]
    exact Cardinal.lift_le.2 hcard
  exact hf.countable

private theorem cof_ne_aleph0 : Order.cof CountableOrdinal ≠ ℵ₀ := by
  rw [Ordinal.cof_Iio, ← Ordinal.lift_cof, Cardinal.cof_omega_one, ← Cardinal.lift_aleph0.{1, 0}]
  exact fun h => (ne_of_gt (by simp : ℵ₀ < (ℵ₁ : Cardinal.{0}))) (Cardinal.lift_inj.1 h)

private def tail (a : CountableOrdinal) : Set CountableOrdinal := Ioi a

private theorem tail_club (a : CountableOrdinal) : IsClub (tail a) := by
  constructor
  · intro S hS hne _ b hb
    obtain ⟨x, hx⟩ := hne
    exact (hS hx).trans_le (hb.1 hx)
  · intro b
    exact ⟨next (max a b), (le_max_left _ _).trans_lt (lt_next _),
      (le_max_right _ _).trans (lt_next _).le⟩

private def limitPoints (U : Set CountableOrdinal) : Set CountableOrdinal :=
  {a | ∀ b < a, ∃ x ∈ U, b < x ∧ x < a}

private theorem limitPoints_club {U : Set CountableOrdinal}
    (hU : ∀ b : CountableOrdinal, ∃ x ∈ U, b < x) : IsClub (limitPoints U) := by
  classical
  constructor
  · intro S hS _ _ a ha b hb
    obtain ⟨x, hx, hbx⟩ := below_lub ha hb
    obtain ⟨y, hy, hby, hyx⟩ := hS hx b hbx
    exact ⟨y, hy, hby, hyx.trans_le (ha.1 hx)⟩
  · intro b
    choose pick hpick hlt using hU
    let s : ℕ → CountableOrdinal := fun n => pick^[n] (pick b)
    have step (n : ℕ) : s (n+1) = pick (s n) := Function.iterate_succ_apply' pick n _
    have hs (n : ℕ) : s n < s (n+1) := by rw [step]; exact hlt _
    have hm (n : ℕ) : s n ∈ U := by
      cases n with
      | zero => exact hpick b
      | succ n => rw [step]; exact hpick _
    have hlu := supNat_lub s
    refine ⟨supNat s, ?_, (hlt b).le.trans (hlu.1 (mem_range_self 0))⟩
    intro z hz
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := below_lub hlu hz
    exact ⟨s n, hm n, hn, (hs n).trans_le (hlu.1 (mem_range_self (n+1)))⟩

private theorem card_le_countable (a : CountableOrdinal) : a.val.card ≤ ℵ₀ := by
  rw [← lt_succ_iff, Cardinal.succ_aleph0, ← Cardinal.lt_ord, Cardinal.ord_aleph]
  exact a.property

private def code (a : CountableOrdinal) (n : ℕ) : CountableOrdinal := by
  refine ⟨ω * a.val + n, ?_⟩
  change ω * a.val + (n : Ordinal) < ω₁
  rw [← Cardinal.ord_aleph, Cardinal.lt_ord, ← Cardinal.succ_aleph0, lt_succ_iff,
    Ordinal.card_add, Ordinal.card_mul, Ordinal.card_omega0, Ordinal.card_nat]
  calc
    ℵ₀ * a.val.card + n ≤ ℵ₀ * ℵ₀ + ℵ₀ :=
      add_le_add (mul_le_mul_right (card_le_countable a) _) (Cardinal.natCast_lt_aleph0 (n := n)).le
    _ = ℵ₀ := by rw [Cardinal.aleph0_mul_aleph0, Cardinal.aleph0_add_aleph0]

private theorem code_val_lt (a b : CountableOrdinal) (n m : ℕ) (h : a < b) : code a n < code b m := by
  change ω * a.val + (n : Ordinal) < ω * b.val + (m : Ordinal)
  calc
    _ < ω * a.val + ω := add_lt_add_right (Ordinal.natCast_lt_omega0 _) _
    _ = ω * succ a.val := by rw [succ_eq_add_one, mul_add, mul_one]
    _ ≤ ω * b.val := mul_le_mul_right (succ_le_of_lt (show a.val < b.val from h)) _
    _ ≤ _ := le_self_add

private theorem code_inj {a b : CountableOrdinal} {n m : ℕ} (h : code a n = code b m) : a = b ∧ n = m := by
  have hab : a = b := by
    rcases lt_trichotomy a b with hab | hab | hab
    · exact ((code_val_lt a b n m hab).ne h).elim
    · exact hab
    · exact ((code_val_lt b a m n hab).ne h.symm).elim
  subst b
  exact ⟨rfl, Nat.cast_injective (add_left_cancel (congrArg Subtype.val h))⟩

private def closedUnderCode : Set CountableOrdinal :=
  {a | ∀ b < a, ∀ n, code b n < a}

private theorem code_club : IsClub closedUnderCode := by
  constructor
  · intro S hS _ _ a ha b hb n
    obtain ⟨x, hx, hbx⟩ := below_lub ha hb
    exact (hS hx b hbx n).trans_le (ha.1 hx)
  · intro b
    let f (a : CountableOrdinal) := next (max a (supNat (code a)))
    let s (n : ℕ) := f^[n] b
    have step (n : ℕ) : s (n+1) = f (s n) := Function.iterate_succ_apply' f n _
    have hlu := supNat_lub s
    refine ⟨supNat s, ?_, hlu.1 (mem_range_self 0)⟩
    intro a ha k
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := below_lub hlu ha
    exact (code_val_lt a (s n) k k hn).trans_le <|
      ((supNat_lub (code (s n))).1 (mem_range_self k)).trans <|
        (le_max_right _ _).trans <| (lt_next _).le.trans <| by
          rw [← show s (n+1) = next (max (s n) (supNat (code (s n)))) from step n]
          exact hlu.1 (mem_range_self (n+1))

private def decode (A : Set CountableOrdinal) (a : CountableOrdinal) : ℕ := by
  classical
  exact if h : ∃ n, code a n ∈ A then h.choose else 0

private theorem decode_correct (c : CountableOrdinal → ℕ) {a b : CountableOrdinal}
    (hb : b < a) (ha : a ∈ closedUnderCode) :
    decode ((range fun x => code x (c x)) ∩ Iio a) b = c b := by
  classical
  have h : ∃ n, code b n ∈ (range fun x => code x (c x)) ∩ Iio a :=
    ⟨c b, mem_range_self b, ha b hb (c b)⟩
  rw [decode, dif_pos h]
  obtain ⟨⟨x, hx⟩, _⟩ := h.choose_spec
  obtain ⟨rfl, hval⟩ := code_inj hx
  exact hval.symm

private def natPoint (n : ℕ) : CountableOrdinal :=
  ⟨n, (Ordinal.natCast_lt_omega0 n).trans omega0_lt_omega_one⟩

private def omegaPoint : CountableOrdinal := ⟨ω, omega0_lt_omega_one⟩

private def IsSuccessor (a : CountableOrdinal) : Prop := ∃ b, a = next b

private noncomputable def features (guess : CountableOrdinal → Set CountableOrdinal) (a : CountableOrdinal) (n : ℕ) : ℕ :=
  decode (guess ⟨a.val.pred, (Ordinal.pred_le_self a.val).trans_lt a.property⟩) (natPoint n)

private theorem realize_features {guess : CountableOrdinal → Set CountableOrdinal}
    (hguess : ∀ A : Set CountableOrdinal, IsStationary {a | guess a = A ∩ Iio a}) (b : CountableOrdinal) (q : ℕ → ℕ) :
    ∃ a, b < a ∧ IsSuccessor a ∧ features guess a = q := by
  classical
  let c (x : CountableOrdinal) := if h : ∃ n, natPoint n = x then q (Nat.find h) else 0
  have hc (n : ℕ) : c (natPoint n) = q n := by
    unfold c
    rw [dif_pos (show ∃ k, natPoint k = natPoint n from ⟨n, rfl⟩)]
    congr 1
    have hfind := congrArg (fun a : CountableOrdinal => a.val) (Nat.find_spec (show ∃ k, natPoint k = natPoint n from ⟨n, rfl⟩))
    exact Nat.cast_injective (show ((Nat.find _ : ℕ) : Ordinal) = (n : Ordinal) from hfind)
  have hclub := code_club.inter cof_ne_aleph0 (tail_club (max b omegaPoint))
  obtain ⟨a, ha, hcode, htail⟩ := hguess (range fun x => code x (c x)) hclub
  refine ⟨next a, ((le_max_left _ _).trans_lt htail).trans (lt_next _), ⟨a, rfl⟩, ?_⟩
  ext n
  have hnat : natPoint n < a := (show natPoint n < omegaPoint from Ordinal.natCast_lt_omega0 n)
    |>.trans ((le_max_right _ _).trans_lt htail)
  have hpred : (⟨(next a).val.pred, (Ordinal.pred_le_self _).trans_lt (next a).property⟩ : CountableOrdinal) = a :=
    Subtype.ext (by simp [next, succ_eq_add_one])
  rw [features, hpred, ha, decode_correct c hnat hcode, hc]

private theorem cofinal_color {f : CountableOrdinal → ℕ → ℕ} (c : CountableOrdinal → ℕ)
    (hr : ∀ b q, ∃ a, b < a ∧ IsSuccessor a ∧ f a = q) :
    ∃ i j : ℕ, ∀ (k : ℕ) (b : CountableOrdinal), ∃ a, b < a ∧ IsSuccessor a ∧ c a = i ∧ k ≤ f a j := by
  classical
  by_contra! h
  choose k b hb using h
  let B := supNat fun i => supNat (b i)
  obtain ⟨a, hBa, hsucc, hfa⟩ := hr B fun j => k j j
  have hba : b (c a) (c a) < a :=
    ((supNat_lub (b (c a))).1 (mem_range_self (c a))).trans_lt <|
      ((supNat_lub (fun i => supNat (b i))).1 (mem_range_self (c a))).trans_lt hBa
  have hbad := hb (c a) (c a) a hba hsucc rfl
  exact (lt_irrefl _) (by simpa only [hfa] using hbad)

private structure GoodLadder (f : CountableOrdinal → ℕ → ℕ) (c : CountableOrdinal → ℕ) (a : CountableOrdinal) where
  ladder : ℕ → CountableOrdinal
  strict : StrictMono ladder
  below : ∀ n, ladder n < a
  cofinal : ∀ b < a, ∃ n, b < ladder n
  succ : ∀ n, IsSuccessor (ladder n)
  color : ℕ
  monochrome : ∀ n, c (ladder n) = color
  coordinate : ℕ
  grows : ∀ n, n ≤ f (ladder n) coordinate

private theorem build_good_ladder {f : CountableOrdinal → ℕ → ℕ} {c : CountableOrdinal → ℕ} {a : CountableOrdinal}
    (ha : omegaPoint < a) (i j : ℕ)
    (h : ∀ (k : ℕ) (b : CountableOrdinal), b < a →
      ∃ x, b < x ∧ x < a ∧ IsSuccessor x ∧ c x = i ∧ k ≤ f x j) :
    Nonempty (GoodLadder f c a) := by
  classical
  have := segment_countable a
  have : Nonempty (Iio a) := ⟨⟨omegaPoint, ha⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Iio a)
  have pick_exists (k : ℕ) (b : Iio a) :
      ∃ x : Iio a, b.val < x.val ∧ IsSuccessor x.val ∧ c x.val = i ∧ k ≤ f x.val j := by
    obtain ⟨x, hbx, hxa, hs, hc, hk⟩ := h k b.val b.property
    exact ⟨⟨x, hxa⟩, hbx, hs, hc, hk⟩
  choose pick hp using pick_exists
  let s : ℕ → Iio a := fun n =>
    Nat.rec (pick 0 (e 0)) (fun k x => pick (k+1) (max x (e (k+1)))) n
  have step (n : ℕ) : s (n+1) = pick (n+1) (max (s n) (e (n+1))) := rfl
  have hs (n : ℕ) : s n < s (n+1) := by
    rw [step]
    exact (le_max_left _ _).trans_lt (hp _ _).1
  have he_lt (n : ℕ) : e n < s n := by
    cases n with
    | zero => exact (hp 0 (e 0)).1
    | succ n =>
      rw [step]
      exact (le_max_right _ _).trans_lt (hp _ _).1
  have facts (n : ℕ) : IsSuccessor (s n).val ∧ c (s n).val = i ∧ n ≤ f (s n).val j := by
    cases n with
    | zero => exact (hp 0 (e 0)).2
    | succ n => rw [step]; exact (hp _ _).2
  refine ⟨⟨fun n => (s n).val, strictMono_nat_of_lt_succ hs, fun n => (s n).property,
    ?_, fun n => (facts n).1, i, fun n => (facts n).2.1, j, fun n => (facts n).2.2⟩⟩
  intro b hb
  obtain ⟨n, hn⟩ := he ⟨b, hb⟩
  have hle := he_lt n
  rw [hn] at hle
  exact ⟨n, hle⟩

private def diamondCarrier (guess : CountableOrdinal → Set CountableOrdinal) : Set CountableOrdinal :=
  {a | Nonempty (GoodLadder (features guess) (decode (guess a)) a)}

private def selectLadder (guess : CountableOrdinal → Set CountableOrdinal) (a : diamondCarrier guess) :
    GoodLadder (features guess) (decode (guess a.val)) a.val :=
  Classical.choice a.property

private theorem successor_not_carrier (guess : CountableOrdinal → Set CountableOrdinal) {x : CountableOrdinal} (hx : IsSuccessor x) :
    x ∉ diamondCarrier guess := by
  rintro ⟨l⟩
  obtain ⟨b, rfl⟩ := hx
  obtain ⟨n, hn⟩ := l.cofinal b (lt_next b)
  exact (not_le_of_gt (l.below n))
    (show succ b.val ≤ (l.ladder n).val from succ_le_of_lt (show b.val < (l.ladder n).val from hn))

private def diamondLadderSystem (guess : CountableOrdinal → Set CountableOrdinal) : LadderSystem where
  carrier := diamondCarrier guess
  ladder a := (selectLadder guess a).ladder
  strict a := (selectLadder guess a).strict
  below a := (selectLadder guess a).below
  cofinal a := (selectLadder guess a).cofinal
  isolated a n := successor_not_carrier guess ((selectLadder guess a).succ n)

private theorem find_monochrome_ladder {guess : CountableOrdinal → Set CountableOrdinal}
    (hguess : ∀ A : Set CountableOrdinal, IsStationary {a | guess a = A ∩ Iio a}) (c : CountableOrdinal → ℕ) :
    ∃ (a : (diamondLadderSystem guess).carrier) (i : ℕ),
      ∀ n, c ((diamondLadderSystem guess).ladder a n) = i := by
  obtain ⟨i, j, h⟩ := cofinal_color c (realize_features hguess)
  let U (k : ℕ) : Set CountableOrdinal := {x | IsSuccessor x ∧ c x = i ∧ k ≤ features guess x j}
  have hU (k : ℕ) : ∀ b : CountableOrdinal, ∃ x ∈ U k, b < x := by
    intro b
    obtain ⟨x, hbx, hs, hc, hk⟩ := h k b
    exact ⟨x, ⟨hs, hc, hk⟩, hbx⟩
  have hclub := (IsClub.iInter_of_countable cof_ne_aleph0
    (fun k => limitPoints_club (hU k))).inter cof_ne_aleph0
      (code_club.inter cof_ne_aleph0 (tail_club omegaPoint))
  obtain ⟨a, ha, hlimits, hcode, htail⟩ := hguess (range fun x => code x (c x)) hclub
  have hcorrect (x : CountableOrdinal) (hx : x < a) : decode (guess a) x = c x := by
    rw [ha]
    exact decode_correct c hx hcode
  have hg : a ∈ diamondCarrier guess := by
    apply build_good_ladder htail i j
    intro k b hb
    obtain ⟨x, ⟨hs, hc, hk⟩, hbx, hxa⟩ := (mem_iInter.mp hlimits k) b hb
    exact ⟨x, hbx, hxa, hs, (hcorrect x hxa).trans hc, hk⟩
  let a' : (diamondLadderSystem guess).carrier := ⟨a, hg⟩
  let l := selectLadder guess a'
  refine ⟨a', l.color, fun n => ?_⟩
  exact (hcorrect (l.ladder n) (l.below n)).symm.trans (l.monochrome n)

/-- A negative answer to Problem 3.67 in any universe satisfying diamond.
Every coordinate gives a colorable subcarrier, but the diamond-selected ladders
defeat every proposed global coloring. -/
theorem diamond_counterexample_to_sigma_additivity (hdiamond : Diamond) :
    ∃ L : LadderSystem, ¬ SigmaAdditive L := by
  obtain ⟨guess, hguess⟩ := hdiamond
  let L := diamondLadderSystem guess
  let A (j : ℕ) : Set L.carrier := {a | (selectLadder guess a).coordinate = j}
  refine ⟨L, fun h => ?_⟩
  have hA (j : ℕ) : Colorable L (A j) := by
    refine ⟨fun x => features guess x j, ?_⟩
    intro a haj k
    refine ⟨k, fun n hn => hn.trans ?_⟩
    change n ≤ features guess ((selectLadder guess a).ladder n) j
    exact haj ▸ (selectLadder guess a).grows n
  obtain ⟨c, hc⟩ := h A hA
  obtain ⟨a, i, hi⟩ := find_monochrome_ladder hguess c
  have ha : a ∈ ⋃ j, A j := mem_iUnion.mpr ⟨(selectLadder guess a).coordinate, rfl⟩
  obtain ⟨m, hm⟩ := hc a ha (i+1)
  exact (Nat.not_succ_le_self i) (hi m ▸ hm m le_rfl)

end

end OMA.S_arxiv_2607_25979

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_25979.main := by
  exact OMA.S_arxiv_2607_25979.diamond_counterexample_to_sigma_additivity
