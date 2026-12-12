import OMAStatements.S_mo_121491
import Mathlib
-- Credit: @pankajarm

namespace OMA.X185W5A

open OMA.S_mo_121491

def grpOf {Q : Type} (oQ : OrdDivGrp Q) : AddCommGroup Q :=
  letI : Zero Q := ⟨oQ.zero⟩
  letI : Add Q := ⟨oQ.add⟩
  letI : Neg Q := ⟨oQ.neg⟩
  { add_assoc := oQ.add_assoc
    zero_add := oQ.zero_add
    add_zero := fun a => by
      show oQ.add a oQ.zero = a
      rw [oQ.add_comm]; exact oQ.zero_add a
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel := fun a => by
      show oQ.add (oQ.neg a) a = oQ.zero
      rw [oQ.add_comm]; exact oQ.add_neg a
    add_comm := oQ.add_comm }

def ordOf {Q : Type} (oQ : OrdDivGrp Q) : LinearOrder Q where
  le := oQ.le
  le_refl := oQ.le_refl
  le_trans := oQ.le_trans
  le_antisymm := oQ.le_antisymm
  le_total := oQ.le_total
  toDecidableLE := oQ.decLe

theorem isoOf {Q : Type} (oQ : OrdDivGrp Q) :
    @IsOrderedAddMonoid Q (grpOf oQ).toAddCommMonoid (ordOf oQ).toPartialOrder.toPreorder := by
  letI := grpOf oQ
  letI := ordOf oQ
  exact { add_le_add_left := fun a b h c => by
            show oQ.le (oQ.add a c) (oQ.add b c)
            rw [oQ.add_comm a c, oQ.add_comm b c]; exact oQ.add_le_add_left a b c h
          add_le_add_right := fun a b h c => oQ.add_le_add_left a b c h }

def ms {Q : Type} {n : Nat} (u : Fin n → Q) : Multiset Q := ((List.ofFn u : List Q) : Multiset Q)

theorem ms_succ {Q : Type} {n : Nat} (u : Fin (n + 1) → Q) :
    ms u = ms (fun i => u i.castSucc) + {u (Fin.last n)} := by
  unfold ms
  rw [List.ofFn_succ', List.concat_eq_append, ← Multiset.coe_add]
  rfl

theorem ms_zero {Q : Type} (u : Fin 0 → Q) : ms u = 0 := by
  unfold ms; simp

theorem ms_map {Q : Type} {n : Nat} (f : Q → Q) (u : Fin n → Q) :
    ms (fun i => f (u i)) = (ms u).map f := by
  unfold ms
  rw [Multiset.map_coe, List.map_ofFn]
  rfl

open Classical in
theorem finCount_eq {Q : Type} (oQ : OrdDivGrp Q) :
    ∀ {n : Nat} (u : Fin n → Q) (q : Q), finCount oQ u q = (ms u).count q
  | 0, u, q => by simp [finCount, ms_zero]
  | n + 1, u, q => by
    rw [finCount, finCount_eq oQ (fun i => u i.castSucc) q, ms_succ, Multiset.count_add]
    congr 1
    by_cases h : u (Fin.last n) = q
    · subst h; simp
    · rw [Multiset.count_singleton]
      simp [h, Ne.symm h]

open Classical in
theorem sm_iff {Q : Type} (oQ : OrdDivGrp Q) {n : Nat} (u v : Fin n → Q) :
    SameMultiset oQ u v ↔ ms u = ms v := by
  rw [Multiset.ext]
  simp only [SameMultiset, finCount_eq]

theorem ms_paired {Q : Type} (oQ : OrdDivGrp Q) {g : Nat} (nu : Fin g → Q) (c : Q) :
    ms (pairedSlopes oQ nu c) = ms nu + (ms nu).map (sub oQ c) := by
  rw [← ms_map]
  unfold ms
  rw [List.ofFn_add, ← Multiset.coe_add]
  congr 3
  · funext i
    simp [pairedSlopes]
  · funext i
    simp [pairedSlopes]

theorem ss {Q : Type} (oQ : OrdDivGrp Q) (c x : Q) : sub oQ c (sub oQ c x) = x := by
  letI := grpOf oQ
  show c - (c - x) = x
  exact sub_sub_cancel c x

theorem c_eq {Q : Type} (oQ : OrdDivGrp Q) {g : Nat} (hg : g ≥ 1) (nu1 nu2 : Fin g → Q)
    (c1 c2 : Q) (h : ms (pairedSlopes oQ nu1 c1) = ms (pairedSlopes oQ nu2 c2)) : c1 = c2 := by
  letI := grpOf oQ
  letI := ordOf oQ
  haveI := isoOf oQ
  have sum_pair : ∀ (c : Q) (s : Multiset Q),
      s.sum + (s.map (sub oQ c)).sum = Multiset.card s • c := by
    intro c s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, Multiset.card_cons, succ_nsmul,
        ← ih]
      have hσ : sub oQ c a = c - a := rfl
      rw [hσ]
      abel
  have h2 := congrArg Multiset.sum h
  rw [ms_paired, ms_paired, Multiset.sum_add, Multiset.sum_add, sum_pair, sum_pair] at h2
  have hc : ∀ nu : Fin g → Q, Multiset.card (ms nu) = g := by
    intro nu; unfold ms; simp
  rw [hc, hc] at h2
  exact (nsmul_right_strictMono (by omega : g ≠ 0)).injective h2

theorem decomp {Q : Type} (σ : Q → Q) (hσ : ∀ x, σ (σ x) = x) :
    ∀ (B A : Multiset Q), A + A.map σ = B + B.map σ →
      ∃ A1 A2 : Multiset Q, A = A1 + A2 ∧ A1 + A2.map σ = B := by
  intro B
  induction B using Multiset.induction_on with
  | empty =>
    intro A h
    simp at h
    exact ⟨0, 0, by simp [h], by simp⟩
  | cons y B ih =>
    intro A h
    have hy : y ∈ A + A.map σ := by rw [h]; simp
    rcases Multiset.mem_add.1 hy with hyA | hyA
    · obtain ⟨A0, rfl⟩ := Multiset.exists_cons_of_mem hyA
      have h' : A0 + A0.map σ = B + B.map σ := by
        simpa only [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons,
          Multiset.cons_inj_right] using h
      obtain ⟨A1, A2, h1, h2⟩ := ih A0 h'
      exact ⟨y ::ₘ A1, A2, by rw [h1, Multiset.cons_add], by rw [Multiset.cons_add, h2]⟩
    · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hyA
      obtain ⟨A0, rfl⟩ := Multiset.exists_cons_of_mem hx
      have h' : A0 + A0.map σ = B + B.map σ := by
        simp only [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons, hσ] at h
        rw [Multiset.cons_swap x] at h
        simpa only [Multiset.cons_inj_right] using h
      obtain ⟨A1, A2, h1, h2⟩ := ih A0 h'
      exact ⟨A1, x ::ₘ A2, by rw [h1, Multiset.add_cons],
        by rw [Multiset.map_cons, Multiset.add_cons, h2]⟩

theorem asc {Q : Type} (s : Multiset Q) (a : Q) : s + {a} = a ::ₘ s := by
  rw [add_comm, Multiset.singleton_add]

theorem realize {Q : Type} (σ : Q → Q) :
    ∀ {g : Nat} (u : Fin g → Q) (A1 A2 : Multiset Q), ms u = A1 + A2 →
      ∃ s : Fin g → Bool, ms (fun i => if s i then σ (u i) else u i) = A1 + A2.map σ
  | 0, u, A1, A2, h => by
    rw [ms_zero] at h
    obtain ⟨rfl, rfl⟩ : A1 = 0 ∧ A2 = 0 := by simpa using h.symm
    exact ⟨fun _ => false, by rw [ms_zero]; simp⟩
  | g + 1, u, A1, A2, h => by
    rw [ms_succ] at h
    have hx : u (Fin.last g) ∈ A1 + A2 := by rw [← h]; simp
    rcases Multiset.mem_add.1 hx with hx1 | hx2
    · obtain ⟨A1', rfl⟩ := Multiset.exists_cons_of_mem hx1
      have h' : ms (fun i => u i.castSucc) = A1' + A2 := by
        rw [asc, Multiset.cons_add] at h
        exact (Multiset.cons_inj_right _).1 h
      obtain ⟨s', hs'⟩ := realize σ (fun i => u i.castSucc) A1' A2 h'
      refine ⟨Fin.snoc s' false, ?_⟩
      rw [ms_succ]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hs']
      simp only [Bool.false_eq_true, if_false]
      rw [asc, Multiset.cons_add]
    · obtain ⟨A2', rfl⟩ := Multiset.exists_cons_of_mem hx2
      have h' : ms (fun i => u i.castSucc) = A1 + A2' := by
        rw [asc, Multiset.add_cons] at h
        exact (Multiset.cons_inj_right _).1 h
      obtain ⟨s', hs'⟩ := realize σ (fun i => u i.castSucc) A1 A2' h'
      refine ⟨Fin.snoc s' true, ?_⟩
      rw [ms_succ]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hs']
      simp only [if_true]
      rw [asc, Multiset.map_cons, Multiset.add_cons]

theorem flip_pair {Q : Type} (σ : Q → Q) (hσ : ∀ x, σ (σ x) = x) :
    ∀ {g : Nat} (s : Fin g → Bool) (u : Fin g → Q),
      ms (fun i => if s i then σ (u i) else u i) +
          (ms (fun i => if s i then σ (u i) else u i)).map σ =
        ms u + (ms u).map σ
  | 0, s, u => by simp [ms_zero]
  | g + 1, s, u => by
    rw [ms_succ, ms_succ u]
    have ih := flip_pair σ hσ (fun i => s i.castSucc) (fun i => u i.castSucc)
    simp only [Multiset.map_add, Multiset.map_singleton]
    rw [add_add_add_comm, ih, add_add_add_comm (ms fun i => u i.castSucc) {u (Fin.last g)}]
    congr 1
    cases s (Fin.last g)
    · simp
    · simp [hσ, add_comm]

theorem part1 : ∀ (Q : Type) (oQ : OrdDivGrp Q) (g : Nat), g ≥ 1 →
      ∀ (nu1 nu2 : Fin g → Q) (c1 c2 : Q),
        SameMultiset oQ (pairedSlopes oQ nu1 c1) (pairedSlopes oQ nu2 c2) ↔
          GSpOrbitEquiv oQ nu1 c1 nu2 c2 := by
  intro Q oQ g hg nu1 nu2 c1 c2
  rw [sm_iff]
  constructor
  · intro h
    have hc := c_eq oQ hg nu1 nu2 c1 c2 h
    subst hc
    rw [ms_paired, ms_paired] at h
    obtain ⟨A1, A2, h1, h2⟩ := decomp (sub oQ c1) (ss oQ c1) _ _ h
    obtain ⟨s, hs⟩ := realize (sub oQ c1) nu1 A1 A2 h1
    refine ⟨rfl, s, ?_⟩
    rw [sm_iff, ← h2]
    exact hs
  · rintro ⟨rfl, s, hs⟩
    rw [sm_iff] at hs
    rw [ms_paired, ms_paired, ← hs]
    exact (flip_pair (sub oQ c1) (ss oQ c1) s nu1).symm

theorem part2a : ∀ (Q : Type) (oQ : OrdDivGrp Q) (n : Nat), n ≥ 1 →
        ∀ (nu1 nu2 : Fin n → Q) (c1 c2 : Q),
          IsInertGaloisInvariant oQ nu1 c1 → IsInertGaloisInvariant oQ nu2 c2 →
          (SameMultiset oQ (pairedSlopes oQ nu1 c1) (pairedSlopes oQ nu2 c2) ↔
            GUOrbitEquiv oQ nu1 c1 nu2 c2) := by
  intro Q oQ n hn nu1 nu2 c1 c2 hi1 hi2
  unfold IsInertGaloisInvariant at hi1 hi2
  rw [sm_iff, ms_map] at hi1 hi2
  rw [sm_iff]
  constructor
  · intro h
    have hc := c_eq oQ hn nu1 nu2 c1 c2 h
    subst hc
    rw [ms_paired, ms_paired, ← hi1, ← hi2] at h
    refine ⟨rfl, (sm_iff _ _ _).2 ?_⟩
    classical
    rw [Multiset.ext]
    intro q
    have := congrArg (Multiset.count q) h
    simp only [Multiset.count_add] at this
    omega
  · rintro ⟨rfl, h⟩
    rw [sm_iff] at h
    rw [ms_paired, ms_paired, h]

theorem par_toggle : ∀ {g : Nat} (s : Fin g → Bool) (i : Fin g),
    parityBool (fun j => if j = i then !s j else s j) = !parityBool s
  | 0, _, i => i.elim0
  | g + 1, s, i => by
    simp only [parityBool]
    induction i using Fin.lastCases with
    | last =>
      have : (fun j : Fin g => if j.castSucc = Fin.last g then !s j.castSucc else s j.castSucc) =
          fun j => s j.castSucc := by
        funext j; simp [Fin.castSucc_ne_last]
      rw [this]
      simp
    | cast i' =>
      have : (fun j : Fin g => if j.castSucc = i'.castSucc then !s j.castSucc else s j.castSucc) =
          fun j => if j = i' then !s j.castSucc else s j.castSucc := by
        funext j; simp [Fin.castSucc_inj]
      rw [this, par_toggle (fun j => s j.castSucc) i']
      have : Fin.last g ≠ i'.castSucc := (Fin.castSucc_ne_last i').symm
      simp [this]

theorem par_false : ∀ {g : Nat}, parityBool (fun _ : Fin g => false) = false
  | 0 => rfl
  | g + 1 => by
    simp only [parityBool]
    rw [par_false]
    rfl

theorem par_single {g : Nat} (i : Fin g) : parityBool (fun j => decide (j = i)) = true := by
  have := par_toggle (fun _ : Fin g => false) i
  rw [par_false] at this
  simpa using this

theorem par_xor : ∀ {g : Nat} (a b : Fin g → Bool),
    parityBool (fun i => xor (a i) (b i)) = xor (parityBool a) (parityBool b)
  | 0, _, _ => rfl
  | g + 1, a, b => by
    simp only [parityBool]
    rw [par_xor (fun i => a i.castSucc) (fun i => b i.castSucc)]
    cases parityBool (fun i => a i.castSucc) <;> cases parityBool (fun i => b i.castSucc) <;>
      cases a (Fin.last g) <;> cases b (Fin.last g) <;> rfl

theorem par_ms {Q : Type} (p : Q → Bool) : ∀ {g : Nat} (u : Fin g → Q),
    parityBool (fun i => p (u i)) = Nat.bodd ((ms u).countP (fun x => p x = true))
  | 0, u => by simp [parityBool, ms_zero]
  | g + 1, u => by
    simp only [parityBool]
    rw [par_ms p (fun i => u i.castSucc), ms_succ, Multiset.countP_add, Nat.bodd_add]
    congr 1
    by_cases h : p (u (Fin.last g)) = true
    · rw [← Multiset.cons_zero, Multiset.countP_cons]; simp [h]
    · rw [← Multiset.cons_zero, Multiset.countP_cons]; simp [h]

def hiB {Q : Type} (oQ : OrdDivGrp Q) (c x : Q) : Bool :=
  !(@decide (oQ.le (oQ.add x x) c) (oQ.decLe _ _))

theorem hiB_flip {Q : Type} (oQ : OrdDivGrp Q) (c x : Q) (hx : oQ.add x x ≠ c) :
    hiB oQ c (sub oQ c x) = !hiB oQ c x := by
  letI := grpOf oQ
  letI := ordOf oQ
  haveI := isoOf oQ
  have key : oQ.le (oQ.add (sub oQ c x) (sub oQ c x)) c ↔ ¬ oQ.le (oQ.add x x) c := by
    show (c - x) + (c - x) ≤ c ↔ ¬ (x + x ≤ c)
    have e1 : (c - x) + (c - x) = (c + c) - (x + x) := by abel
    have hx' : x + x ≠ c := hx
    rw [e1, sub_le_iff_le_add, add_le_add_iff_left, not_le, lt_iff_le_and_ne]
    constructor
    · intro h; exact ⟨h, fun h' => hx' h'.symm⟩
    · intro h; exact h.1
  unfold hiB
  by_cases h : oQ.le (oQ.add x x) c
  · have h2 : ¬ oQ.le (oQ.add (sub oQ c x) (sub oQ c x)) c := fun h2 => key.1 h2 h
    rw [@decide_eq_true _ (oQ.decLe _ _) h, @decide_eq_false _ (oQ.decLe _ _) h2]
    rfl
  · have h2 : oQ.le (oQ.add (sub oQ c x) (sub oQ c x)) c := key.2 h
    rw [@decide_eq_true _ (oQ.decLe _ _) h2, @decide_eq_false _ (oQ.decLe _ _) h]
    rfl

theorem part3a : ∀ (Q : Type) (oQ : OrdDivGrp Q) (g : Nat), g ≥ 1 →
        ∀ (nu1 nu2 : Fin g → Q) (c1 c2 : Q),
          (∃ i : Fin g, oQ.add (nu1 i) (nu1 i) = c1) →
          SameMultiset oQ (pairedSlopes oQ nu1 c1) (pairedSlopes oQ nu2 c2) →
          GSOOrbitEquiv oQ nu1 c1 nu2 c2 := by
  intro Q oQ g hg nu1 nu2 c1 c2 ⟨i, hi⟩ h
  obtain ⟨rfl, s, hs⟩ := (part1 Q oQ g hg nu1 nu2 c1 c2).1 h
  by_cases hp : parityBool s = false
  · exact ⟨rfl, s, hp, hs⟩
  · have hmid : sub oQ c1 (nu1 i) = nu1 i := by
      letI := grpOf oQ
      rw [← hi]
      show (nu1 i + nu1 i) - nu1 i = nu1 i
      exact add_sub_cancel_right _ _
    refine ⟨rfl, fun j => if j = i then !s j else s j, ?_, ?_⟩
    · rw [par_toggle]
      simpa using hp
    · have : signFlip oQ (fun j => if j = i then !s j else s j) c1 nu1 =
          signFlip oQ s c1 nu1 := by
        funext j
        unfold signFlip
        by_cases hj : j = i
        · subst hj
          cases s j <;> simp [hmid]
        · simp [hj]
      rw [this]
      exact hs

theorem part3b : ∀ (Q : Type) (oQ : OrdDivGrp Q) (g : Nat), g ≥ 1 →
        ∀ (nu1 : Fin g → Q) (c1 : Q),
          (∀ i : Fin g, oQ.add (nu1 i) (nu1 i) ≠ c1) →
          ∃ nu2 : Fin g → Q,
            SameMultiset oQ (pairedSlopes oQ nu1 c1) (pairedSlopes oQ nu2 c1) ∧
            ¬ GSOOrbitEquiv oQ nu1 c1 nu2 c1 := by
  intro Q oQ g hg nu1 c1 hmid
  let e : Fin g → Bool := fun j => decide (j = ⟨0, by omega⟩)
  refine ⟨signFlip oQ e c1 nu1,
    (part1 Q oQ g hg nu1 _ c1 c1).2 ⟨rfl, e, (sm_iff _ _ _).2 rfl⟩, ?_⟩
  rintro ⟨-, s, hs, hsm⟩
  rw [sm_iff] at hsm
  have hpar : ∀ t : Fin g → Bool,
      parityBool (fun i => hiB oQ c1 (signFlip oQ t c1 nu1 i)) =
        xor (parityBool t) (parityBool (fun i => hiB oQ c1 (nu1 i))) := by
    intro t
    rw [← par_xor]
    congr 1
    funext i
    unfold signFlip
    cases t i
    · simp
    · simp [hiB_flip oQ c1 (nu1 i) (hmid i)]
  have h1 := hpar s
  have h2 := hpar e
  rw [par_ms (hiB oQ c1), hsm, ← par_ms (hiB oQ c1)] at h1
  rw [h1, hs, par_single] at h2
  cases parityBool (fun i => hiB oQ c1 (nu1 i)) <;> simp at h2

theorem part3c : ∀ (g : Nat), g ≥ 1 →
        ∃ (nu1 nu2 : Fin g → Int),
          SameMultiset intOrdGrp (pairedSlopes intOrdGrp nu1 1) (pairedSlopes intOrdGrp nu2 1) ∧
          ¬ GSOOrbitEquiv intOrdGrp nu1 1 nu2 1 := by
  intro g hg
  obtain ⟨nu2, h1, h2⟩ := part3b Int intOrdGrp g hg (fun _ => 0) 1
    (fun _ => by show (0 : Int) + 0 ≠ 1; omega)
  exact ⟨fun _ => 0, nu2, h1, h2⟩

theorem part2b : SameMultiset intOrdGrp (pairedSlopes intOrdGrp unitarySplit2A 1)
                              (pairedSlopes intOrdGrp unitarySplit2B 1) ∧
        ¬ GUOrbitEquiv intOrdGrp unitarySplit2A 1 unitarySplit2B 1 := by
  refine ⟨?_, ?_⟩
  · intro q
    simp [finCount, pairedSlopes, unitarySplit2A, unitarySplit2B, sub, intOrdGrp, Fin.last]
    split_ifs <;> omega
  · rintro ⟨-, h⟩
    have := h 0
    revert this
    decide

theorem part2c : finSum intOrdGrp unitarySplit3A = finSum intOrdGrp unitarySplit3B ∧
        SameMultiset intOrdGrp (pairedSlopes intOrdGrp unitarySplit3A 6)
                               (pairedSlopes intOrdGrp unitarySplit3B 6) ∧
        ¬ GUOrbitEquiv intOrdGrp unitarySplit3A 6 unitarySplit3B 6 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro q
    simp [finCount, pairedSlopes, unitarySplit3A, unitarySplit3B, sub, intOrdGrp, Fin.last]
    split_ifs <;> omega
  · rintro ⟨-, h⟩
    have := h 5
    revert this
    decide

theorem all121491 : type_of% @OMA.S_mo_121491.main :=
  ⟨part1, ⟨part2a, part2b, part2c⟩, ⟨part3a, part3b, part3c⟩⟩

end OMA.X185W5A

theorem OMA.solution : type_of% @OMA.S_mo_121491.main := OMA.X185W5A.all121491
