import OMAStatements.S_mo_349186

/-!
# Bounded rank separation in computable order games

A strategy fails if a finite reachable transcript records an atom mismatch or
admits a legal challenge on which its reply is illegal. Well-foundedness of the
clock lets every reachable history extend to a terminal one under a winning
strategy. Atomic disagreement therefore cannot be concealed at an earlier stage.

For a prescribed rank bound, it suffices to separate one order from opponents
up to that bound. No challenge against higher ranks is required for that order.
Effective composition of winning strategies then makes a least-rank opponent
that still admits a winning strategy unsimplifiable. Conversely, arbitrarily
large unsimplifiable orders give bounded rank separation.
-/

namespace OMA.R_mo_349186_R1

open OMA.S_mo_349186

private abbrev Strategy := History × Challenge → ℕ

/-- Check a finite recorded transcript against the given strategy. -/
private def followsBool (X A B : OrderData) (strategy : Strategy) : History → Bool
  | [] => true
  | (move, reply) :: history =>
    followsBool X A B strategy history && legalChallenge X A B history move &&
      legalReply A B move reply && (strategy (history, move) == reply)

private theorem followsBool_spec {X A B : OrderData} {s : Strategy} (h : History) :
    followsBool X A B s h = true ↔ Follows X A B s h := by
  induction h with
  | nil => exact ⟨fun _ => .start, fun _ => rfl⟩
  | cons round history ih =>
    rcases round with ⟨move, reply⟩
    constructor
    · intro h
      simp only [followsBool, Bool.and_eq_true, beq_iff_eq, ih] at h
      have hr : s (history, move) = reply := by tauto
      subst reply
      exact .next (by tauto) (by tauto) (by tauto)
    · intro h
      cases h with
      | next hf hc hr => simp [followsBool, ih.mpr hf, hc, hr]

/-- An empty final check asks for an atom mismatch. A supplied challenge asks
for an illegal reply to that challenge. Both checks require a reachable history. -/
private def fails (X A B : OrderData) (s : Strategy) (h : History) : Option Challenge → Bool
  | none => followsBool X A B s h && !agreesOnAtoms A B h
  | some move => followsBool X A B s h && legalChallenge X A B h move &&
    !legalReply A B move (s (h, move))

private theorem agrees_tail {A B : OrderData} {round : Challenge × ℕ} {history : History}
    (h : agreesOnAtoms A B (round :: history) = true) : agreesOnAtoms A B history = true := by
  simp only [agreesOnAtoms, List.all_eq_true] at h ⊢
  exact fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)

private theorem clock_member {X A B : OrderData} {h : History} {move : Challenge}
    (hl : legalChallenge X A B h move = true) : X.contains move.1 = true := by
  rcases move with ⟨c, side, a⟩
  simp only [legalChallenge, Bool.and_eq_true] at hl
  tauto

private theorem clock_decreases {X A B : OrderData} {h : History} {move previous : Challenge} {r : ℕ}
    (hl : legalChallenge X A B ((previous, r) :: h) move = true) :
    X.precedes (move.1, previous.1) = true := by
  rcases move with ⟨c, side, a⟩
  simp only [legalChallenge, List.all_cons, Bool.and_eq_true] at hl
  tauto

private theorem agrees_at_reachable (X : ComputableWellOrder) (A B : OrderData) (s : Strategy)
    (success : ∀ h, Follows X.order A B s h →
      (∀ move, legalChallenge X.order A B h move = true → legalReply A B move (s (h, move)) = true) ∧
      ((¬ ∃ move, legalChallenge X.order A B h move = true) → agreesOnAtoms A B h = true))
    {h : History} (hf : Follows X.order A B s h) : agreesOnAtoms A B h = true := by
  classical
  have nonempty_agrees (c : X.order.Domain) :
      ∀ (move : Challenge) (r : ℕ) (history : History), move.1 = c.val →
        Follows X.order A B s ((move, r) :: history) →
          agreesOnAtoms A B ((move, r) :: history) = true := by
    induction c using X.wellOrder.wf.induction with
    | h c ih =>
      intro move r history hc hfollow
      let h := (move, r) :: history
      by_cases last : ∃ next, legalChallenge X.order A B h next = true
      · obtain ⟨next, hnext⟩ := last
        let d : X.order.Domain := ⟨next.1, clock_member hnext⟩
        have hd : X.order.lt d c := by
          change X.order.precedes (next.1, c.val) = true
          rw [← hc]
          exact clock_decreases hnext
        have hh : Follows X.order A B s ((next, s (h, next)) :: h) :=
          .next hfollow hnext ((success h hfollow).1 next hnext)
        exact agrees_tail (ih d hd next (s (h, next)) h rfl hh)
      · exact (success h hfollow).2 last
  cases h with
  | nil => rfl
  | cons round history =>
    rcases round with ⟨move, reply⟩
    have hm : X.order.contains move.1 = true := by
      cases hf with
      | next _ hl _ => exact clock_member hl
    exact nonempty_agrees ⟨move.1, hm⟩ move reply history rfl hf

/-- For a well-founded clock, winning strategies are exactly the computable
strategies with no finite failing transcript. -/
theorem win_iff_finite_checks (X A B : ComputableWellOrder) :
    hasComputableWin X.order A.order B.order ↔ ∃ s : Strategy, Computable s ∧
      ∀ (h : History) (next : Option Challenge), fails X.order A.order B.order s h next = false := by
  constructor
  · rintro ⟨s, hs, success⟩
    refine ⟨s, hs, fun h next => ?_⟩
    by_cases hf : Follows X.order A.order B.order s h
    · have ht := (followsBool_spec h).mpr hf
      cases next with
      | none => simp [fails, ht, agrees_at_reachable X _ _ s success hf]
      | some move =>
        by_cases hc : legalChallenge X.order A.order B.order h move = true
        · simp [fails, ht, hc, (success h hf).1 move hc]
        · simp [fails, Bool.eq_false_iff.mpr hc]
    · have ht : followsBool X.order A.order B.order s h = false :=
        Bool.eq_false_iff.mpr fun hcheck => hf ((followsBool_spec h).mp hcheck)
      cases next <;> simp [fails, ht]
  · rintro ⟨s, hs, pass⟩
    refine ⟨s, hs, fun h hf => ?_⟩
    have ht := (followsBool_spec h).mpr hf
    exact ⟨fun move hc => by simpa [fails, ht, hc] using pass h (some move),
      fun _ => by simpa [fails, ht] using pass h none⟩

private theorem self_win (X A : OrderData) : hasComputableWin X A A := by
  let echo : Strategy := fun input => input.2.2.2
  have pairs_eq (h : History) (hf : Follows X A A echo h) :
      ∀ p ∈ h, (pairedElements p).1 = (pairedElements p).2 := by
    induction hf with
    | start => simp
    | @next history move _ _ _ ih =>
      intro p hp
      rcases List.mem_cons.mp hp with he | ht
      · subst p
        rcases move with ⟨clock, side, value⟩
        cases side <;> rfl
      · exact ih p ht
  refine ⟨echo, Computable.snd.comp (Computable.snd.comp Computable.snd), fun h hf => ⟨?_, ?_⟩⟩
  · rintro ⟨clock, side, element⟩ hc
    cases side <;> simp [legalChallenge, Bool.and_eq_true] at hc <;>
      simpa [legalReply, echo] using hc.2
  · intro _
    simp only [agreesOnAtoms, List.all_eq_true]
    intro a ha b hb
    rw [pairs_eq h hf a ha, pairs_eq h hf b hb]
    simp

/-- With one fixed clock, construct an order that defeats each computable
strategy against opponents at or below a prescribed ordinal bound. -/
def H1 : Prop :=
  ∃ X : ComputableWellOrder, ∀ bound : Ordinal.{0}, bound < churchKleene →
    ∃ A : ComputableWellOrder, A.orderType < churchKleene ∧
      ∀ B : ComputableWellOrder, B.orderType ≤ bound →
        ∀ s : Strategy, Computable s →
          ∃ (h : History) (next : Option Challenge), fails X.order A.order B.order s h next = true

/-- Winning strategies can be composed while keeping the same clock. The
intermediate order can serve as the reply in one game and the challenge in the
other, in either direction. -/
def H2 : Prop :=
  ∀ (X A B C : ComputableWellOrder),
    hasComputableWin X.order A.order B.order → hasComputableWin X.order B.order C.order →
      hasComputableWin X.order A.order C.order

private theorem no_win_of_failures (X A B : ComputableWellOrder)
    (bad : ∀ s : Strategy, Computable s →
      ∃ (h : History) (next : Option Challenge), fails X.order A.order B.order s h next = true) :
    ¬ hasComputableWin X.order A.order B.order := by
  intro win
  obtain ⟨s, hs, pass⟩ := (win_iff_finite_checks X A B).mp win
  obtain ⟨h, next, fail⟩ := bad s hs
  rw [pass h next] at fail
  contradiction

/-- The bounded-rank separation obligation is necessary for the conjecture. -/
theorem bounded_separation_of_main (original : type_of% @OMA.S_mo_349186.main) : H1 := by
  classical
  obtain ⟨X, large⟩ := original
  refine ⟨X, fun bound hb => ?_⟩
  obtain ⟨A, hlarge, hck, hhard⟩ := large bound hb
  refine ⟨A, hck, fun B hB s hs => ?_⟩
  by_contra! not_bad
  have hwin := (win_iff_finite_checks X A B).mpr ⟨s, hs, fun h next => Bool.eq_false_iff.mpr (not_bad h next)⟩
  exact hhard ⟨B, hB.trans_lt hlarge, hwin⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_349186.main := by
  intro bounded compose
  obtain ⟨X, build⟩ := bounded
  refine ⟨X, fun bound hb => ?_⟩
  obtain ⟨A, hA, separated⟩ := build bound hb
  let ranks : Set Ordinal.{0} :=
    {α | ∃ B : ComputableWellOrder, B.orderType = α ∧ hasComputableWin X.order A.order B.order}
  have hA_mem : A.orderType ∈ ranks := ⟨A, rfl, self_win X.order A.order⟩
  obtain ⟨α, ⟨B, he, hAB⟩, minimal⟩ := wellFounded_lt.has_min ranks ⟨A.orderType, hA_mem⟩
  subst α
  have hlarge : bound < B.orderType := by
    by_contra! hB
    exact no_win_of_failures X A B (separated B hB) hAB
  have hle : B.orderType ≤ A.orderType := by
    exact le_of_not_gt (minimal A.orderType hA_mem)
  refine ⟨B, hlarge, hle.trans_lt hA, ?_⟩
  rintro ⟨C, hc, hBC⟩
  exact minimal C.orderType ⟨C, rfl, compose X A B C hAB hBC⟩ hc

end OMA.R_mo_349186_R1
