import OMAStatements.S_mo_429788
import Mathlib

/-!
Following D. Taranovsky's comment on the question: if `κ^{<κ} < 2^κ` then `κ` is LOI. If player 2
has a winning strategy `s`, take `S = {s}`. Otherwise every strategy `s₂` of player 2 loses to some
`s₁`, the play leaving `T` at a position `p`; the strategy that just replays `p` beats `s₂` too.
These replay strategies are indexed by positions, so there are at most `κ^{<κ}` of them. For
`κ` the least cardinal with `2^κ > 2^ℵ₀`, `κ ≤ 2^ℵ₀` and `κ^{<κ} ≤ 2^ℵ₀ < 2^κ`, and `κ > ℵ₀`.
-/

open Cardinal OMA.S_mo_429788

private lemma play_eq {κ : Cardinal.{0}} (turn : Ordinal.{0} → Bool) (s₁ s₂ : Strategy κ)
    (a : Idx κ) :
    play turn s₁ s₂ a =
      if turn (Ordinal.ToType.toOrd a).1 then s₁ ⟨a, fun i => play turn s₁ s₂ i.1⟩
      else s₂ ⟨a, fun i => play turn s₁ s₂ i.1⟩ := by
  unfold play
  rw [WellFounded.fix_eq]

/-- The strategy that replays the position `p`. -/
private noncomputable def follow {κ : Cardinal.{0}} (p : Position κ) : Strategy κ :=
  fun q => if h : q.1 < p.1 then p.2 ⟨q.1, h⟩ else q.1

private lemma follow_agree {κ : Cardinal.{0}} (turn : Ordinal.{0} → Bool) (s₁ s₂ : Strategy κ)
    (a : Idx κ) : ∀ b : Idx κ, b < a →
    play turn (follow (initSeg (play turn s₁ s₂) a)) s₂ b = play turn s₁ s₂ b := by
  intro b
  induction b using WellFoundedLT.induction with
  | _ b ih =>
  intro hb
  have hpre : (fun i : Set.Iio b => play turn (follow (initSeg (play turn s₁ s₂) a)) s₂ i.1)
      = fun i => play turn s₁ s₂ i.1 := by
    funext i
    exact ih i.1 i.2 (lt_trans i.2 hb)
  rw [play_eq turn (follow _) s₂ b, hpre]
  split_ifs with ht
  · simp [follow, initSeg, hb]
  · rw [play_eq turn s₁ s₂ b, if_neg ht]

private lemma loi_of {κ : Cardinal.{0}} (hκ : (1 : Cardinal.{0}) < 2 ^ κ)
    (hpos : #(Position κ) < 2 ^ κ)
    (turn : Ordinal.{0} → Bool) : IsLOI turn κ := by
  intro T _
  by_cases h : ∃ s₂ : Strategy κ, ∀ s₁ : Strategy κ, ¬ PlayerOneWins T (play turn s₁ s₂)
  · right
    obtain ⟨s₂, hs₂⟩ := h
    exact ⟨{s₂}, by simpa using hκ, fun s₁ => ⟨s₂, rfl, hs₂ s₁⟩⟩
  · left
    push Not at h
    refine ⟨Set.range follow, lt_of_le_of_lt Cardinal.mk_range_le hpos, fun s₂ => ?_⟩
    obtain ⟨s₁, hw⟩ := h s₂
    unfold PlayerOneWins at hw
    obtain ⟨a, ha⟩ := hw
    refine ⟨follow (initSeg (play turn s₁ s₂) a), ⟨_, rfl⟩, ?_⟩
    have heq : initSeg (play turn (follow (initSeg (play turn s₁ s₂) a)) s₂) a
        = initSeg (play turn s₁ s₂) a := by
      unfold initSeg
      congr 1
      funext i
      exact follow_agree turn s₁ s₂ a i.1 i.2
    unfold PlayerOneWins
    exact ⟨a, by rw [heq]; exact ha⟩

private lemma exists_kappa : ∃ κ : Cardinal.{0}, ℵ₀ < κ ∧ #(Position κ) < 2 ^ κ := by
  let s : Set Cardinal.{0} := {μ | (2 : Cardinal.{0}) ^ ℵ₀ < 2 ^ μ}
  have hne : s.Nonempty := ⟨2 ^ ℵ₀, Cardinal.cantor _⟩
  let κ := sInf s
  have hκ : (2 : Cardinal.{0}) ^ ℵ₀ < 2 ^ κ := csInf_mem hne
  have hmin : ∀ μ < κ, (2 : Cardinal.{0}) ^ μ ≤ 2 ^ ℵ₀ := fun μ hμ =>
    not_lt.1 (notMem_of_lt_csInf' (s := s) hμ)
  have hκle : κ ≤ 2 ^ ℵ₀ := csInf_le' (Cardinal.cantor _)
  have hκ0 : ℵ₀ < κ := by
    by_contra h
    push Not at h
    exact absurd hκ (not_lt.2 (Cardinal.power_le_power_left two_ne_zero h))
  refine ⟨κ, hκ0, ?_⟩
  have hc : ℵ₀ ≤ (2 : Cardinal.{0}) ^ ℵ₀ := (Cardinal.cantor ℵ₀).le
  have hterm : ∀ a : Idx κ, #(Set.Iio a → Idx κ) ≤ 2 ^ ℵ₀ := by
    intro a
    have hI : #(Set.Iio a) < κ := Cardinal.mk_Iio_toType_ord_lt a
    rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_ord_toType]
    calc κ ^ #(Set.Iio a) ≤ (2 ^ ℵ₀) ^ #(Set.Iio a) := Cardinal.power_le_power_right hκle
      _ = 2 ^ (ℵ₀ * #(Set.Iio a)) := Cardinal.power_mul.symm
      _ ≤ 2 ^ ℵ₀ := hmin _ (lt_of_le_of_lt (Cardinal.mul_le_max_of_aleph0_le_left le_rfl)
          (max_lt hκ0 hI))
  calc #(Position κ) = Cardinal.sum (fun a : Idx κ => #(Set.Iio a → Idx κ)) :=
        Cardinal.mk_sigma _
    _ ≤ Cardinal.sum (fun _ : Idx κ => (2 : Cardinal.{0}) ^ ℵ₀) := Cardinal.sum_le_sum _ _ hterm
    _ = κ * 2 ^ ℵ₀ := by rw [Cardinal.sum_const', Cardinal.mk_ord_toType]
    _ ≤ 2 ^ ℵ₀ * 2 ^ ℵ₀ := mul_le_mul_left hκle _
    _ = 2 ^ ℵ₀ := Cardinal.mul_eq_self hc
    _ < 2 ^ κ := hκ

theorem OMA.solution : type_of% @OMA.S_mo_429788.main := by
  obtain ⟨κ, hκ0, hpos⟩ := exists_kappa
  have h1 : (1 : Cardinal.{0}) < 2 ^ κ :=
    lt_trans (lt_trans Cardinal.one_lt_aleph0 hκ0) (Cardinal.cantor κ)
  exact ⟨κ, hκ0, fun turn => loi_of h1 hpos turn⟩
