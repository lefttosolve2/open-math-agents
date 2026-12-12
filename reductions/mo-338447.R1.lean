import OMAStatements.S_mo_338447

/-!
# Bounded blank-tape halting: three machine construction lemmas

Source: https://mathoverflow.net/questions/338447/halting-problem-for-bounded-length-programs
Credit: @treybeathard-jpg
-/

namespace OMA.R_mo_338447_R1

open Turing StateTransition OMA.S_mo_338447

private lemma stateCode_inj {n : ℕ} : Function.Injective (@stateCode n) := by
  intro q p h
  apply Fin.ext
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < Nat.log 2 n + 1
  · exact congrFun (List.ofFn_injective h) ⟨i,hi⟩
  · have hle : n < 2 ^ i := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
      (Nat.pow_le_pow_right (by decide) (le_of_not_gt hi))
    rw [Nat.testBit_eq_false_of_lt (q.isLt.trans hle),
      Nat.testBit_eq_false_of_lt (p.isLt.trans hle)]

private lemma markBits_inj : Function.Injective markBits := by
  intro l r
  induction l generalizing r with
  | nil => cases r <;> simp [markBits]
  | cons a l ih =>
    cases r with
    | nil => simp [markBits]
    | cons b r => simp only [markBits, List.cons.injEq, true_and]; exact fun h => ⟨h.1, ih h.2⟩

private lemma markBits_length (l : List Bool) : (markBits l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [markBits, List.length_cons, ih]; omega

private lemma stepCode_length {n : ℕ} (z : Option (Fin n × TM0.Stmt Bool)) :
    (stepCode z).length = Nat.log 2 n + 4 := by
  rcases z with _ | ⟨q, (_ | b)⟩
  · simp [stepCode]
  · rename_i d; cases d <;> simp [stepCode, stateCode]
  · simp [stepCode, stateCode]

private lemma stepCode_inj {n : ℕ} : Function.Injective (@stepCode n) := by
  intro x y
  rcases x with _ | ⟨q, (d | b)⟩ <;> rcases y with _ | ⟨r, (e | c)⟩
  all_goals try cases d
  all_goals try cases e
  all_goals try exact fun _ => rfl
  all_goals
    simp only [stepCode]
    intro h
    obtain ⟨ha,hb⟩ := List.append_inj h (by simp [stateCode])
    simp_all [stateCode_inj.eq_iff]

private lemma rows_inj {n k : ℕ} {f g : Fin n → List Bool}
    (hf : ∀ q, (f q).length = k) (hg : ∀ q, (g q).length = k)
    (he : (List.ofFn f).flatten = (List.ofFn g).flatten) :
    ∀ q, f q = g q := by
  induction n with
  | zero => intro q; exact Fin.elim0 q
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.flatten_cons, List.flatten_cons] at he
    obtain ⟨h0,h⟩ := List.append_inj he ((hf 0).trans (hg 0).symm)
    intro q
    refine Fin.cases h0 ?_ q
    exact ih (f := fun i => f i.succ) (g := fun i => g i.succ)
      (fun i => hf _) (fun i => hg _) h

private lemma row_length {n : ℕ} [NeZero n] (M : TM0.Machine Bool (Fin n)) (q : Fin n) :
    (rowCode M q).length = 2 * (Nat.log 2 n + 4) := by
  rw [rowCode, List.length_append, stepCode_length, stepCode_length, two_mul]

theorem encode_size {n m : ℕ} [NeZero n] [NeZero m] (M : TM0.Machine Bool (Fin n))
    (N : TM0.Machine Bool (Fin m)) (h : encode n M = encode m N) : n = m := by
  have h' := congrArg (fun l : List Bool => (l.takeWhile id).length) (markBits_inj h)
  simpa [List.takeWhile_append, List.takeWhile_replicate] using h'

theorem encode_inj (n : ℕ) [NeZero n] : Function.Injective (encode n) := by
  intro M N h
  have h₀ := List.append_inj_right (markBits_inj h) rfl
  have h₁ := (List.cons.inj h₀).2
  have he := rows_inj (row_length M) (row_length N) h₁
  funext q b
  have heq := List.append_inj (show stepCode (M q false) ++ stepCode (M q true) =
    stepCode (N q false) ++ stepCode (N q true) from he q) (by rw [stepCode_length, stepCode_length])
  cases b
  · exact stepCode_inj heq.1
  · exact stepCode_inj heq.2

theorem encode_length (n : ℕ) [NeZero n] (M : TM0.Machine Bool (Fin n)) :
    (encode n M).length = 2 * (n + (n * (2 * (Nat.log 2 n + 4)) + 1)) + 1 := by
  simp only [encode, markBits_length, List.length_append, List.length_replicate,
    List.length_cons, List.length_flatten, List.map_ofFn]
  rw [show List.length ∘ rowCode M = (fun _ : Fin n => 2 * (Nat.log 2 n + 4)) from
    funext (row_length M), List.ofFn_const, List.sum_replicate, smul_eq_mul]

theorem encode_le (n : ℕ) [NeZero n] (M : TM0.Machine Bool (Fin n)) :
    (encode n M).length ≤ 24 * n * (Nat.log 2 n + 1) := by
  rw [encode_length]
  have hn := NeZero.pos n
  nlinarith [Nat.zero_le (n * Nat.log 2 n)]

private lemma reaches_fuel {σ : Type*} (f : σ → Option σ) {a b : σ}
    (h : StateTransition.Reaches f a b) :
    ∃ N : ℕ, (fun x : Option σ => x.bind f)^[N] (some a) = some b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hs ih =>
    obtain ⟨N,hN⟩ := ih
    exact ⟨N+1, by rw [Function.iterate_succ_apply', hN]; exact hs⟩

private lemma fuel_dom {σ : Type*} (f : σ → Option σ) (a : σ) (N : ℕ)
    (h : (fun x : Option σ => x.bind f)^[N] (some a) = none) :
    (StateTransition.eval f a).Dom := by
  induction N generalizing a with
  | zero => cases h
  | succ N ih =>
    rw [Function.iterate_succ_apply] at h
    simp only [Option.bind_some] at h
    cases he : f a with
    | none =>
      exact Part.dom_iff_mem.mpr ⟨a, StateTransition.mem_eval.mpr
        ⟨Relation.ReflTransGen.refl, he⟩⟩
    | some b =>
      have hab : StateTransition.Reaches f a b := Relation.ReflTransGen.single he
      rw [StateTransition.reaches_eval hab]
      exact ih b (by simpa only [he] using h)

theorem halts_iff_stops {n : ℕ} [NeZero n] (M : TM0.Machine Bool (Fin n)) :
    Halts M ↔ ∃ N : ℕ, StopsBy M N := by
  change (StateTransition.eval (TM0.step M) (TM0.init [])).Dom ↔ _
  constructor
  · intro h
    obtain ⟨b,hb⟩ := Part.dom_iff_mem.mp h
    obtain ⟨h₁,h₂⟩ := StateTransition.mem_eval.mp hb
    obtain ⟨N,hN⟩ := reaches_fuel _ h₁
    refine ⟨N+1, ?_⟩
    rw [StopsBy, Option.isNone_iff_eq_none, Function.iterate_succ_apply', hN]
    exact h₂
  · rintro ⟨N,hN⟩
    exact fuel_dom _ _ N (Option.isNone_iff_eq_none.mp hN)

theorem stopsBy_mono {n : ℕ} [NeZero n] (M : TM0.Machine Bool (Fin n)) :
    Monotone (StopsBy M) := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    intro ha
    have hb := Option.isNone_iff_eq_none.mp (show StopsBy M b from ih ha)
    rw [StopsBy, Function.iterate_succ_apply', hb]
    rfl

theorem exists_max_clock (n : ℕ) [NeZero n] :
    ∃ (B : TM0.Machine Bool (Fin n)) (N : ℕ), StopsBy B N ∧
    (∀ k < N, ¬ StopsBy B k) ∧
    ∀ M : TM0.Machine Bool (Fin n), Halts M ↔ StopsBy M N := by
  classical
  let S := {M : TM0.Machine Bool (Fin n) | Halts M}
  have hfin : S.Finite := Set.Finite.of_injOn
    (f := encode n) (fun M _ => encode_le n M) (encode_inj n).injOn
    (List.finite_length_le Bool (24 * n * (Nat.log 2 n + 1)))
  let Z : TM0.Machine Bool (Fin n) := fun _ _ => none
  have hz : Z ∈ S := (halts_iff_stops Z).mpr ⟨1, rfl⟩
  let τ := fun M : TM0.Machine Bool (Fin n) =>
    if h : Halts M then Nat.find ((halts_iff_stops M).mp h) else 0
  have hne : hfin.toFinset.Nonempty := ⟨Z, hfin.mem_toFinset.mpr hz⟩
  obtain ⟨B,hB,hmax⟩ := hfin.toFinset.exists_max_image τ hne
  have hbh : Halts B := hfin.mem_toFinset.mp hB
  have hf := (halts_iff_stops B).mp hbh
  refine ⟨B,τ B,?_,?_,?_⟩
  · simpa [τ, hbh] using Nat.find_spec hf
  · intro k hk
    exact Nat.find_min hf (by simpa [τ,hbh] using hk)
  · intro M
    constructor
    · intro hm
      have hx := Nat.find_spec ((halts_iff_stops M).mp hm)
      exact stopsBy_mono M (hmax M (hfin.mem_toFinset.mpr hm))
        (by simpa [τ,hm] using hx)
    · intro h
      exact (halts_iff_stops M).mpr ⟨_, h⟩

private theorem FirstTrackShift.refl {Γ : Type*} [Inhabited Γ] (T : Tape (Γ × Bool)) :
    FirstTrackShift T T := ⟨0, fun _ => by simp⟩

private theorem FirstTrackShift.trans {Γ : Type*} [Inhabited Γ] {T₀ T₁ T₂ : Tape (Γ × Bool)}
    (h₁ : FirstTrackShift T₀ T₁) (h₂ : FirstTrackShift T₁ T₂) : FirstTrackShift T₀ T₂ := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  exact ⟨b + a, fun i => by rw [hb, ha, add_assoc]⟩

private theorem lift_printer_step {Γ PS US : Type*} [Inhabited Γ] [Inhabited PS] [Inhabited US]
    (P : TM0.Machine Bool PS) (U : TM0.Machine (Γ × Bool) US)
    {q : PS} {T : Tape (Γ × Bool)} {p' : TM0.Cfg Bool PS}
    (h : TM0.step P ⟨q, T.map (secondTrack Γ)⟩ = some p') :
    ∃ T' : Tape (Γ × Bool),
      T'.map (secondTrack Γ) = p'.Tape ∧
      TM0.step (trackProgram P U) ⟨Sum.inr q, T⟩ = some ⟨Sum.inr p'.q, T'⟩ ∧
      FirstTrackShift T T' := by
  cases hp : P q T.head.2 with
  | none => simp [TM0.step, secondTrack, hp] at h
  | some a =>
    obtain ⟨r, act⟩ := a
    cases act with
    | move d =>
      have hc : p' = ⟨r, (T.map (secondTrack Γ)).move d⟩ := by
        simpa [TM0.step, secondTrack, hp] using h.symm
      subst p'
      refine ⟨T.move d, Tape.map_move _ _ _, ?_, ?_⟩
      · simp [TM0.step, trackProgram, hp, printerAction]
      · cases d
        · exact ⟨-1, fun i => by simp [sub_eq_add_neg]⟩
        · exact ⟨1, fun i => by simp⟩
    | write v =>
      have hc : p' = ⟨r, (T.map (secondTrack Γ)).write v⟩ := by
        simpa [TM0.step, secondTrack, hp] using h.symm
      subst p'
      refine ⟨T.write (T.head.1, v), by simp [secondTrack], ?_, ⟨0, ?_⟩⟩
      · simp [TM0.step, trackProgram, hp, printerAction]
      · intro i
        rw [add_zero, Tape.write_nth]
        by_cases hi : i = 0 <;> simp [hi]

theorem lift_printer {Γ PS US : Type*} [Inhabited Γ] [Inhabited PS] [Inhabited US]
    (P : TM0.Machine Bool PS) (U : TM0.Machine (Γ × Bool) US)
    {p p' : TM0.Cfg Bool PS} (h : TM0.Reaches P p p') :
    ∀ T : Tape (Γ × Bool), T.map (secondTrack Γ) = p.Tape →
      ∃ T' : Tape (Γ × Bool),
        T'.map (secondTrack Γ) = p'.Tape ∧
        TM0.Reaches (trackProgram P U) ⟨Sum.inr p.q, T⟩ ⟨Sum.inr p'.q, T'⟩ ∧
        FirstTrackShift T T' := by
  induction h with
  | refl =>
    intro T hT
    exact ⟨T, hT, .refl, FirstTrackShift.refl T⟩
  | @tail b c hpb hbc ih =>
    intro T hT
    obtain ⟨T₁, h₁, hr₁, hs₁⟩ := ih T hT
    have hstep : TM0.step P ⟨b.q, T₁.map (secondTrack Γ)⟩ = some c := by
      rw [h₁]
      exact hbc
    obtain ⟨T₂, h₂, hr₂, hs₂⟩ := lift_printer_step P U hstep
    exact ⟨T₂, h₂, .tail hr₁ hr₂, FirstTrackShift.trans hs₁ hs₂⟩

private theorem lift_evaluator_step {Γ PS US : Type*} [Inhabited Γ] [Inhabited PS] [Inhabited US]
    (P : TM0.Machine Bool PS) (U : TM0.Machine (Γ × Bool) US)
    (c : TM0.Cfg (Γ × Bool) US) :
    TM0.step (trackProgram P U) (liftEvaluator (PS := PS) c) =
      (TM0.step U c).map liftEvaluator := by
  rcases c with ⟨q, T⟩
  cases h : U q T.head <;> simp [TM0.step, trackProgram, liftEvaluator, h]

theorem run_tracks {Γ : Type*} {PS US : Type} [Inhabited Γ] [Inhabited PS] [Inhabited US]
    (P : TM0.Machine Bool PS) (U : TM0.Machine (Γ × Bool) US)
    {T : Tape (Γ × Bool)} {p₁ : TM0.Cfg Bool PS}
    (hP : p₁ ∈ StateTransition.eval (TM0.step P) ⟨default, T.map (secondTrack Γ)⟩) :
    ∃ T₁ : Tape (Γ × Bool),
      T₁.map (secondTrack Γ) = p₁.Tape ∧ FirstTrackShift T T₁ ∧
      (StateTransition.eval (TM0.step (trackProgram P U)) ⟨Sum.inr default, T⟩ =
        (StateTransition.eval (TM0.step U) ⟨default, T₁⟩).map liftEvaluator) := by
  obtain ⟨hreach, hstop⟩ := StateTransition.mem_eval.mp hP
  obtain ⟨T₁, hT₁, hlift, hshift⟩ := lift_printer P U hreach T rfl
  refine ⟨T₁, hT₁, hshift, ?_⟩
  have hp : P p₁.q T₁.head.2 = none := by
    have hnone : P p₁.q p₁.Tape.head = none := by
      have := hstop
      cases h : P p₁.q p₁.Tape.head <;> simp [TM0.step, h] at this ⊢
    simpa [← hT₁, secondTrack] using hnone
  have hswitch : TM0.step (trackProgram P U) ⟨Sum.inr p₁.q, T₁⟩ =
      some (liftEvaluator ⟨default, T₁⟩) := by
    simp [TM0.step, trackProgram, hp, liftEvaluator]
  have hr := hlift.tail hswitch
  rw [StateTransition.reaches_eval hr]
  refine StateTransition.tr_eval' (TM0.step U) (TM0.step (trackProgram P U))
    (liftEvaluator (Γ := Γ) (PS := PS) (US := US)) ?_ ⟨default, T₁⟩
  apply StateTransition.fun_respects.mpr
  intro a
  cases h : TM0.step U a with
  | none => simp [StateTransition.FRespects, lift_evaluator_step, h]
  | some b => exact Relation.TransGen.single (by simp [lift_evaluator_step, h])

private theorem pad_step {k n : ℕ} [NeZero k] [NeZero n] (hkn : k ≤ n)
    (M : TM0.Machine Bool (Fin k)) (c : TM0.Cfg Bool (Fin k)) :
    TM0.step (padMachine hkn M) (padConfig hkn c) =
      (TM0.step M c).map (padConfig hkn) := by
  obtain ⟨q, T⟩ := c
  cases h : M q T.head <;> simp [TM0.step, padMachine, padConfig, q.isLt, h]

private theorem pad_stops {k n : ℕ} [NeZero k] [NeZero n] (hkn : k ≤ n)
    (M : TM0.Machine Bool (Fin k)) (N : ℕ) :
    StopsBy (padMachine hkn M) N ↔ StopsBy M N := by
  let f (x : Option (TM0.Cfg Bool (Fin k))) := x.bind (TM0.step M)
  let g (x : Option (TM0.Cfg Bool (Fin n))) := x.bind (TM0.step (padMachine hkn M))
  have hInit : padConfig hkn (TM0.init []) = TM0.init [] := rfl
  have hi : g^[N] (some (TM0.init [])) =
      (f^[N] (some (TM0.init []))).map (padConfig hkn) := by
    induction N with
    | zero => simp [hInit]
    | succ N ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      generalize f^[N] (some (TM0.init [])) = z
      cases z <;> simp [f, g, pad_step]
  change (g^[N] (some (TM0.init []))).isNone = true ↔
    (f^[N] (some (TM0.init []))).isNone = true
  rw [hi, Option.isNone_map]

private theorem blank_second (w : List Bool) :
    (Tape.mk₁ (markedInput w)).map (secondTrack InputTrack) = Tape.mk₁ [] := by
  rw [Tape.map_mk₁]
  unfold Tape.mk₁ Tape.mk₂
  congr 1
  apply ListBlank.ext
  intro j
  simp only [ListBlank.nth_mk]
  have he : ∀ b ∈ markedInput w, (secondTrack InputTrack) b = false := by
    intro b hb
    simp only [markedInput, List.mem_cons, List.mem_map] at hb
    rcases hb with rfl | ⟨a, _, rfl⟩ <;> rfl
  rw [List.map_congr_left he]
  simp only [List.map_const', List.getI_nil]
  by_cases hj : j < (markedInput w).length
  · have hj' : j < (List.replicate (markedInput w).length false).length := by simpa using hj
    rw [List.getI_eq_getElem _ hj', List.getElem_replicate]; rfl
  · exact List.getI_eq_default _ (by simpa using le_of_not_gt hj)

/-- Introspective printing with a linear state bound for strings of length O(n log n). -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 0 < n → ∀ w : List Bool,
    w.length ≤ 24 * n * (Nat.log 2 n + 1) →
    ∃ (Q : Type) (hq : Fintype Q) (hqi : Inhabited Q) (P : @TM0.Machine Bool Q hqi),
      @Fintype.card Q hq ≤ C * n ∧
      ∃ c ∈ StateTransition.eval (TM0.step P) (TM0.init []), PrintedWord w c.Tape

/-- One fixed interpreter implements bounded simulation using the printed clock program. -/
def H2 : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (hq : Inhabited Q)
    (U : @TM0.Machine (InputTrack × Bool) Q hq), InterpretsClock U


/-- Ordinary subroutine compilation. The binary blank-tape program stores n, enumerates
all the transition tables of sizes 1 to n and runs D on each marked code. It simulates
every table that receives a positive answer. Each simulated step takes at least one
transition, with a further transition for final termination. This compiler contract
requires no correctness of D's answers. -/
def H3 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ) (Q : Type) [Fintype Q] [Inhabited Q]
    (D : TM0.Machine (InputTrack × Bool) Q),
    ∃ (m : ℕ) (_hm : NeZero m) (P : TM0.Machine Bool (Fin m)),
      m ≤ C * (Fintype.card Q + Nat.log 2 n + 1) ∧
      ((∀ (k : ℕ) [NeZero k], k ≤ n → ∀ M : TM0.Machine Bool (Fin k),
        ∃ a : Prop, Answers D (Tape.mk₁ (markedInput (encode k M))) a) →
        (Halts P ↔ ∀ (k : ℕ) [NeZero k], k ≤ n → ∀ M : TM0.Machine Bool (Fin k),
          Answers D (Tape.mk₁ (markedInput (encode k M))) True → Halts M) ∧
        ∀ t : ℕ, StopsBy P t → ∀ (k : ℕ) [NeZero k], k ≤ n →
          ∀ M : TM0.Machine Bool (Fin k),
          Answers D (Tape.mk₁ (markedInput (encode k M))) True →
          ∃ r : ℕ, r < t ∧ StopsBy M r)

theorem linear_upper (hprint : H1) (hinterp : H2) : LinearUpper := by
  obtain ⟨C, hC⟩ := hprint
  obtain ⟨US, hUS, iUS, U, hU⟩ := hinterp
  let _ := hUS
  let _ := iUS
  refine ⟨C + Fintype.card US + 1, by omega, ?_⟩
  intro n hn
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨B, N, hB, hBmin, hmax⟩ := exists_max_clock n
  obtain ⟨PS, hPS, iPS, P, hsize, p, hp, hword⟩ :=
    hC n hn (encode n B) (encode_le n B)
  let _ := hPS
  let _ := iPS
  refine ⟨US ⊕ PS, inferInstance, inferInstance, trackProgram P U, ?_, ?_⟩
  · rw [Fintype.card_sum]
    grw [hsize]
    have hsmall : Fintype.card US ≤ Fintype.card US * n := by
      simpa using Nat.mul_le_mul_left (Fintype.card US) hn
    rw [Nat.add_mul, Nat.add_mul]
    omega
  · intro k hk hkn M
    let T := Tape.mk₁ (markedInput (encode k M))
    have hbp : p ∈ StateTransition.eval (TM0.step P) ⟨default, T.map (secondTrack InputTrack)⟩ := by
      rw [show T.map (secondTrack InputTrack) = Tape.mk₁ [] from blank_second _]
      exact hp
    obtain ⟨T₁, hT₁, hs, he⟩ := run_tracks P U hbp
    have hword' : PrintedWord (encode n B) (T₁.map (secondTrack InputTrack)) := hT₁ ▸ hword
    obtain ⟨c, hc, ha⟩ := hU B M N T₁ hB hBmin hs hword'
    refine ⟨liftEvaluator c, ?_, ?_⟩
    · change liftEvaluator c ∈ StateTransition.eval (TM0.step (trackProgram P U))
        ⟨Sum.inr default, T⟩
      rw [he]
      exact (Part.mem_map_iff _).mpr ⟨c, hc, rfl⟩
    · change (c.Tape.head.2 = true ↔ Halts M)
      rw [ha, ← pad_stops hkn M N, ← hmax]
      simp only [halts_iff_stops, pad_stops]


private lemma sq_pow2 (k : ℕ) (hk : 4 ≤ k) : k^2 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ 2 k]; nlinarith

private lemma log_bound (C n : ℕ) (hn : 2^(4*C+4) ≤ n) :
    2*C*(Nat.log 2 n + 1) ≤ n := by
  have h : 4*C+4 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  calc
    _ ≤ (Nat.log 2 n)^2 := by nlinarith
    _ ≤ 2^(Nat.log 2 n) := sq_pow2 _ (by omega)
    _ ≤ n := Nat.pow_log_le_self _ hn'.ne'

theorem linear_lower (h : H3) : LinearLower := by
  classical
  obtain ⟨C,hC,hwrap⟩ := h
  refine ⟨2*C,2^(4*C+4),by positivity,?_⟩
  intro n hn Q _ _ D hd
  obtain ⟨m,hm,P,hsize,hprop⟩ := hwrap n Q D
  let _ : NeZero m := hm
  obtain ⟨hh,ht⟩ := hprop (fun k _ hk M => ⟨_,hd k hk M⟩)
  have hp : Halts P := by
    refine hh.mpr ?_
    intro k _ hk M hy
    obtain ⟨c,hc,hca⟩ := hd k hk M
    obtain ⟨d,hd',hda⟩ := hy
    have he : c = d := Part.mem_unique hc hd'
    exact hca.mp (he.symm ▸ hda.mpr trivial)
  have hgt : n < m := by
    by_contra! hle
    have hy : Answers D (Tape.mk₁ (markedInput (encode m P))) True := by
      rw [← propext (iff_true_intro hp)]
      exact hd m hle P
    have hstop := (halts_iff_stops P).mp hp
    obtain ⟨r,hr,hr'⟩ := ht _ (Nat.find_spec hstop) m hle P hy
    exact Nat.find_min hstop hr hr'
  nlinarith [log_bound C n hn]


theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_338447.main := by
  intro hPrint hInterpret hWrapper
  exact ⟨linear_upper hPrint hInterpret, linear_lower hWrapper⟩

end OMA.R_mo_338447_R1
